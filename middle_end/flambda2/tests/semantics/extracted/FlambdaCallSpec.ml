open BinInt
open BinNums
open BinPos
open Datatypes
open FlambdaEvalSpec
open FlambdaHeapSpec
open FlambdaKindModel
open FlambdaMapSpec
open FlambdaModel
open FlambdaPrimitiveModel
open FlambdaPrimitiveSpec
open FlambdaStateSpec
open FlambdaSubkindSpec
open FlambdaValueSpec
open ListDef
open PeanoNat

(** val kinds_agree_on_prefix : flambda_kind list list -> flambda_kind list list
    -> bool **)

let rec kinds_agree_on_prefix params args =
  match params with
  | [] -> true
  | param :: params0 -> (
    match args with
    | [] -> true
    | arg :: args0 -> kinds_eqb param arg && kinds_agree_on_prefix params0 args0
    )

(** val is_one_param_of_kind_value : arity -> bool **)

let is_one_param_of_kind_value = function
  | [] -> false
  | a0 :: l -> (
    match a0 with
    | Singleton k -> (
      match k with
      | Value -> ( match l with [] -> true | _ :: _ -> false)
      | _ -> false)
    | Unboxed_product _ -> false)

(** val partial_or_over_application : arity -> arity -> arity -> arity -> bool **)

let partial_or_over_application args_arity return_arity params_arity
    result_arity =
  let provided = length args_arity in
  let params = length params_arity in
  kinds_agree_on_prefix
    (unarize_per_parameter params_arity)
    (unarize_per_parameter args_arity)
  &&
  if Nat.ltb params provided
  then is_one_param_of_kind_value result_arity
  else
    (Nat.ltb O provided && Nat.ltb provided params)
    && is_one_param_of_kind_value return_arity

(** val with_extra_args : cont_value -> value list -> cont_value **)

let with_extra_args c extra =
  match extra with [] -> c | _ :: _ -> Extra_args (c, extra)

(** val call_code : value -> code -> value list -> arity -> arity -> cont_value
    -> cont_value -> static_env -> heap -> read_record -> step_result **)

let call_code closure c vs args_arity return_arity return_to exn_to statics hp
    rd =
  if binds_statics (code_body c)
  then Undefined
  else if
    negb
      ((kinds_eqb (map kind_of_value vs) (unarize args_arity)
       && kinds_per_parameter_eqb
            (unarize_per_parameter args_arity)
            (unarize_per_parameter (code_params_arity c)))
      && arity_eqb return_arity (code_result_arity c))
  then Undefined
  else if negb (values_of_subkinds statics vs (code_params_subkinds c))
  then Undefined
  else
    match
      bind_params (code_params c) vs
        (my_closure_bound
           (code_is_my_closure_used c)
           (code_my_closure c) closure)
    with
    | Some callee_vars ->
      Step
        { state_expr = code_body c;
          state_vars = callee_vars;
          state_conts =
            [ ( code_return_continuation c,
                Return_at (unarize return_arity, return_to) );
              code_exn_continuation c, exn_to ];
          state_statics = statics;
          state_heap = hp;
          state_reads = rd
        }
    | None -> Undefined

type call_shape =
  | Full_call of value * code * value list * arity
  | Over_call of value * code * value list * value list * arity * arity
  | Partial_call of value

(** val tuple_access : nat -> block_access_kind **)

let tuple_access size =
  Block_access_values (Some Z0, Some (Z.of_nat size), Any_value)

(** val tuple_fields_from : static_env -> nat -> value -> nat -> nat -> value
    list option **)

let rec tuple_fields_from statics size tuple field = function
  | O -> Some []
  | S count0 -> (
    match
      eval_prim statics
        (Unary (Block_load (tuple_access size, Immutable, Z.of_nat field)))
        (tuple :: [])
    with
    | Some v -> (
      match tuple_fields_from statics size tuple (S field) count0 with
      | Some vs -> Some (v :: vs)
      | None -> None)
    | None -> None)

(** val tuple_fields : static_env -> nat -> value -> value list option **)

let tuple_fields statics size tuple =
  tuple_fields_from statics size tuple O size

(** val detuple : static_env -> nat -> value list -> arity -> (value list *
    arity) option **)

let detuple statics size vs args_arity =
  match vs with
  | [] -> None
  | tuple :: rest -> (
    match args_arity with
    | [] -> None
    | first :: rest_arity -> (
      if
        negb
          (kinds_eqb (map kind_of_value vs) (unarize args_arity)
          && kinds_eqb (unarize_component first) (Value :: []))
      then None
      else
        match tuple_fields statics size tuple with
        | Some fields ->
          Some
            ( app fields rest,
              app (arity_of_kinds (repeat Value size)) rest_arity )
        | None -> None))

(** val arguments_for_code : static_env -> code -> value list -> arity -> (value
    list * arity) option **)

let arguments_for_code statics c vs args_arity =
  if code_is_tupled c
  then detuple statics (cardinal_unarized (code_params_arity c)) vs args_arity
  else Some (vs, args_arity)

(** val shape_of_code_call : value -> code -> value list -> arity -> arity ->
    call_shape option **)

let shape_of_code_call closure c vs args_arity return_arity =
  let provided = length args_arity in
  let params = length (code_params_arity c) in
  if Nat.eqb provided params
  then Some (Full_call (closure, c, vs, args_arity))
  else if
    negb
      (kinds_eqb (map kind_of_value vs) (unarize args_arity)
      && partial_or_over_application args_arity return_arity
           (code_params_arity c) (code_result_arity c))
  then None
  else if Nat.ltb params provided
  then
    let size = cardinal_unarized (code_params_arity c) in
    Some
      (Over_call
         ( closure,
           c,
           firstn size vs,
           skipn size vs,
           firstn params args_arity,
           partially_apply args_arity params ))
  else if code_is_tupled c
  then None
  else Some (Partial_call (Value_partial_application (closure, vs, args_arity)))

(** val code_ids_allow : code_id list option -> code_id -> bool **)

let code_ids_allow code_ids called =
  match code_ids with Some ids -> among called ids | None -> true

(** val known_arity_full : static_env -> code_id -> arity -> bool **)

let known_arity_full statics called args_arity =
  match args_arity with
  | [] -> false
  | _ :: _ -> (
    match lookup called statics.static_code with
    | Some c ->
      negb (code_is_tupled c)
      && Nat.eqb (length args_arity) (length (code_params_arity c))
    | None -> false)

(** val shape_of_closure_call : static_env -> value -> call_kind -> value list
    -> arity -> arity -> call_shape option **)

let shape_of_closure_call statics closure kind vs args_arity return_arity =
  match closure_of statics closure with
  | Some p ->
    let called, _ = p in
    let expected =
      match kind with
      | Direct named -> Pos.eqb called named
      | Indirect_unknown_arity -> true
      | Indirect_known_arity code_ids ->
        code_ids_allow code_ids called
        && known_arity_full statics called args_arity
    in
    if expected
    then
      match lookup called statics.static_code with
      | Some c -> (
        match arguments_for_code statics c vs args_arity with
        | Some p0 ->
          let vs', args_arity' = p0 in
          shape_of_code_call closure c vs' args_arity' return_arity
        | None -> None)
      | None -> None
    else None
  | None -> None

(** val shape_of_call : static_env -> value -> call_kind -> value list -> arity
    -> arity -> call_shape option **)

let shape_of_call statics callee kind vs args_arity return_arity =
  match kind with
  | Indirect_unknown_arity -> (
    match partial_application_of callee with
    | Some p -> (
      let p0, applied_arity = p in
      let closure, applied = p0 in
      match args_arity with
      | [] -> None
      | _ :: _ ->
        if kinds_eqb (map kind_of_value vs) (unarize args_arity)
        then
          shape_of_closure_call statics closure Indirect_unknown_arity
            (app applied vs)
            (app applied_arity args_arity)
            return_arity
        else None)
    | None ->
      shape_of_closure_call statics callee kind vs args_arity return_arity)
  | _ -> shape_of_closure_call statics callee kind vs args_arity return_arity

(** val no_closure : value **)

let no_closure = Value_const (Tagged_immediate Z0)

(** val shape_of_no_callee_call : static_env -> call_kind -> value list -> arity
    -> call_shape option **)

let shape_of_no_callee_call statics kind vs args_arity =
  match kind with
  | Direct named -> (
    match lookup named statics.static_code with
    | Some c ->
      if code_is_tupled c || code_is_my_closure_used c
      then None
      else Some (Full_call (no_closure, c, vs, args_arity))
    | None -> None)
  | _ -> None

(** val run_call : (value -> step_result) -> call_shape option -> arity ->
    cont_value -> cont_value -> static_env -> heap -> read_record -> step_result
    **)

let run_call return_partial shape return_arity return_to exn_to statics hp rd =
  match shape with
  | Some c0 -> (
    match c0 with
    | Full_call (closure, c, vs, args_arity) ->
      call_code closure c vs args_arity return_arity return_to exn_to statics hp
        rd
    | Over_call (closure, c, vs, remaining, args_arity, remaining_arity) ->
      call_code closure c vs args_arity (code_result_arity c)
        (Over_application
           (remaining, remaining_arity, return_arity, return_to, exn_to))
        exn_to statics hp rd
    | Partial_call partial -> return_partial partial)
  | None -> Undefined
