open BinPos
open Datatypes
open FlambdaApplyContExpr
open FlambdaApplyExpr
open FlambdaArity
open FlambdaCode
open FlambdaCodeMetadata
open FlambdaContainerTypesSpec
open FlambdaIdentifiers
open FlambdaKind
open FlambdaPrimitiveLawsSpec
open FlambdaTermLanguage
open List
open ListDef
open OxCamlOption

type kind_env = flambda_kind finite_map

type arity_env = flambda_kind list finite_map

type slot_kinds = flambda_kind finite_map

(** val has_kind : flambda_kind option -> flambda_kind -> bool **)

let has_kind found kind =
  match found with Some kind' -> kind_eqb kind' kind | None -> false

(** val has_arity : flambda_kind list option -> flambda_kind list -> bool **)

let has_arity found expected =
  match found with Some found0 -> kinds_eqb found0 expected | None -> false

(** val kind_of_simple : kind_env -> simple -> flambda_kind option **)

let kind_of_simple kinds = function
  | Var x -> lookup x kinds
  | Symbol _ -> Some Value
  | Const c -> Some (kind_of_const c)

(** val kinds_of_simples : kind_env -> simple list -> flambda_kind list option **)

let rec kinds_of_simples kinds = function
  | [] -> Some []
  | s :: args0 -> (
    match kind_of_simple kinds s with
    | Some k -> (
      match kinds_of_simples kinds args0 with
      | Some ks -> Some (k :: ks)
      | None -> None)
    | None -> None)

(** val bind_param_kinds : variable list -> flambda_kind list -> kind_env ->
    kind_env option **)

let rec bind_param_kinds params params_kinds kinds =
  match params with
  | [] -> ( match params_kinds with [] -> Some kinds | _ :: _ -> None)
  | x :: params0 -> (
    match params_kinds with
    | [] -> None
    | k :: params_kinds0 ->
      bind_param_kinds params0 params_kinds0 ((x, k) :: kinds))

(** val handler_arities : (continuation * continuation_handler) list ->
    arity_env **)

let handler_arities handlers = map_values handler_kinds handlers

(** val value_slots_well_kinded : slot_kinds -> kind_env -> (value_slot *
    simple) list -> bool **)

let value_slots_well_kinded slots kinds value_slots =
  forallb
    (fun pat ->
      let slot, s = pat in
      match lookup slot slots with
      | Some kind -> has_kind (kind_of_simple kinds s) kind
      | None -> false)
    value_slots

(** val kind_of_named : slot_kinds -> kind_env -> named -> flambda_kind option **)

let kind_of_named slots kinds = function
  | Simple s -> kind_of_simple kinds s
  | Prim (p, args) -> (
    match kinds_of_simples kinds args with
    | Some _ -> Some (prim_result_kind p)
    | None -> None)
  | Set_of_closures (_, value_slots) ->
    if value_slots_well_kinded slots kinds value_slots then Some Value else None
  | Closure_of_set (_, _, value_slots) ->
    if value_slots_well_kinded slots kinds value_slots then Some Value else None
  | Project_value_slot (slot, closure) -> (
    match kind_of_simple kinds closure with
    | Some _ -> lookup slot slots
    | None -> None)
  | Project_value_slot_from (_, slot, closure) -> (
    match kind_of_simple kinds closure with
    | Some _ -> lookup slot slots
    | None -> None)
  | Project_function_slot (_, _, closure) -> (
    match kind_of_simple kinds closure with
    | Some _ -> Some Value
    | None -> None)

(** val static_const_well_kinded : slot_kinds -> kind_env -> static_const ->
    bool **)

let static_const_well_kinded slots kinds = function
  | Static_const_set_of_closures (_, value_slots) ->
    value_slots_well_kinded slots kinds value_slots
  | Static_const_closure_of_set (_, _, _, value_slots) ->
    value_slots_well_kinded slots kinds value_slots
  | Static_const_block (_, fields) ->
    forallb (fun s -> has_kind (kind_of_simple kinds s) Value) fields
  | Static_const_boxed_number contents -> (
    match kind_of_simple kinds contents with
    | Some kind -> is_some (boxable_number_of_kind kind)
    | None -> false)
  | Static_const_immutable_string _ -> true
  | Static_const_immutable_value_array elements ->
    forallb (fun s -> has_kind (kind_of_simple kinds s) Value) elements

(** val trap_action_in_scope : arity_env -> apply_cont -> bool **)

let trap_action_in_scope conts ac =
  match ac.ac_trap_action with
  | Some action -> is_bound (trap_action_handler action) conts
  | None -> true

(** val apply_cont_well_kinded : kind_env -> arity_env -> apply_cont -> bool **)

let apply_cont_well_kinded kinds conts ac =
  trap_action_in_scope conts ac
  &&
  match lookup ac.ac_continuation conts with
  | Some params_kinds ->
    has_arity (kinds_of_simples kinds ac.ac_args) params_kinds
  | None -> false

(** val apply_well_kinded : kind_env -> arity_env -> apply_expr -> bool **)

let apply_well_kinded kinds conts ap =
  ((((match ap.ap_callee with
       | Some callee -> is_some (kind_of_simple kinds callee)
       | None -> true)
    && is_some (kinds_of_simples kinds ap.ap_args))
   && has_arity
        (kinds_of_simples kinds (exn_extra_simples ap))
        (map snd ap.ap_exn_extra_args))
  && has_arity (lookup ap.ap_continuation conts) (unarize ap.ap_return_arity))
  && has_arity
       (lookup ap.ap_exn_continuation conts)
       (Value :: map snd ap.ap_exn_extra_args)

(** val well_kinded : slot_kinds -> kind_env -> arity_env -> expr -> bool **)

let well_kinded slots =
  let rec well_kinded0 kinds conts = function
    | Let (x, kind, defining_expr, body) ->
      has_kind (kind_of_named slots kinds defining_expr) kind
      && well_kinded0 ((x, kind) :: kinds) conts body
    | Let_set_of_closures (bound_vars, function_decls, value_slots, body) -> (
      value_slots_well_kinded slots kinds value_slots
      &&
      match
        bind_param_kinds bound_vars (map (fun _ -> Value) function_decls) kinds
      with
      | Some body_kinds -> well_kinded0 body_kinds conts body
      | None -> false)
    | Let_static (bindings, body) ->
      forallb (binding_well_kinded kinds) bindings
      && well_kinded0 kinds conts body
    | Let_cont_non_recursive (k, h, body) ->
      handler_well_kinded kinds conts h
      && well_kinded0 kinds ((k, handler_kinds h) :: conts) body
    | Let_cont_recursive (handlers, body) ->
      forallb
        (fun pat ->
          let _, h = pat in
          handler_well_kinded kinds (app (handler_arities handlers) conts) h)
        handlers
      && well_kinded0 kinds (app (handler_arities handlers) conts) body
    | Apply ap -> apply_well_kinded kinds conts ap
    | Apply_cont ac -> apply_cont_well_kinded kinds conts ac
    | Switch (scrutinee, arms) ->
      has_kind
        (kind_of_simple kinds scrutinee)
        (Naked_number Kind_naked_immediate)
      && forallb (fun arm -> apply_cont_well_kinded kinds conts (snd arm)) arms
    | Invalid -> true
  and handler_well_kinded kinds conts = function
    | Handler (params, metadata, handler) -> (
      distinct params
      &&
      match bind_param_kinds params metadata.hm_params_kinds kinds with
      | Some handler_kinds0 -> well_kinded0 handler_kinds0 conts handler
      | None -> false)
  and binding_well_kinded kinds = function
    | Bind_code (_, c) -> code_well_kinded c
    | Bind_deleted_code _ -> true
    | Bind_symbol (_, const) -> static_const_well_kinded slots kinds const
  and code_well_kinded = function
    | Code
        ( params,
          my_closure,
          return_continuation,
          exn_continuation,
          metadata,
          body ) -> (
      distinct (my_closure :: params)
      &&
      match
        bind_param_kinds params
          (unarize metadata.cm_params_arity)
          (my_closure_bound metadata.cm_is_my_closure_used my_closure Value)
      with
      | Some body_kinds ->
        well_kinded0 body_kinds
          [ return_continuation, unarize metadata.cm_result_arity;
            exn_continuation, Value :: [] ]
          body
      | None -> false)
  in
  well_kinded0

(** val unit_arities : continuation -> continuation -> arity_env **)

let unit_arities unit_return unit_exn =
  [unit_return, Value :: []; unit_exn, Value :: []]

(** val well_kinded_unit : slot_kinds -> continuation -> continuation -> expr ->
    bool **)

let well_kinded_unit slots unit_return unit_exn e =
  well_kinded slots [] (unit_arities unit_return unit_exn) e

(** val apply_cont_returns_at_kinds : continuation -> flambda_kind list ->
    kind_env -> apply_cont -> bool **)

let apply_cont_returns_at_kinds ret result kinds ac =
  negb (Pos.eqb ac.ac_continuation ret)
  || has_arity (kinds_of_simples kinds ac.ac_args) result

(** val apply_returns_at_kinds : continuation -> flambda_kind list -> apply_expr
    -> bool **)

let apply_returns_at_kinds ret result ap =
  negb (Pos.eqb ap.ap_exn_continuation ret)
  && (negb (Pos.eqb ap.ap_continuation ret)
     || kinds_eqb (unarize ap.ap_return_arity) result)

(** val returns_at_kinds : continuation -> flambda_kind list -> kind_env -> expr
    -> bool **)

let rec returns_at_kinds ret result kinds = function
  | Let (x, kind, _, body) ->
    returns_at_kinds ret result ((x, kind) :: kinds) body
  | Let_set_of_closures (bound_vars, function_decls, _, body) -> (
    match
      bind_param_kinds bound_vars (map (fun _ -> Value) function_decls) kinds
    with
    | Some body_kinds -> returns_at_kinds ret result body_kinds body
    | None -> false)
  | Let_static (_, body) -> returns_at_kinds ret result kinds body
  | Let_cont_non_recursive (k, h, body) ->
    (negb (Pos.eqb k ret) && handler_returns_at_kinds ret result kinds h)
    && returns_at_kinds ret result kinds body
  | Let_cont_recursive (handlers, body) ->
    (negb (is_bound ret handlers)
    && forallb
         (fun pat ->
           let _, h = pat in
           handler_returns_at_kinds ret result kinds h)
         handlers)
    && returns_at_kinds ret result kinds body
  | Apply ap -> apply_returns_at_kinds ret result ap
  | Apply_cont ac -> apply_cont_returns_at_kinds ret result kinds ac
  | Switch (_, arms) ->
    forallb
      (fun arm -> apply_cont_returns_at_kinds ret result kinds (snd arm))
      arms
  | Invalid -> true

(** val handler_returns_at_kinds : continuation -> flambda_kind list -> kind_env
    -> continuation_handler -> bool **)

and handler_returns_at_kinds ret result kinds = function
  | Handler (params, metadata, handler) -> (
    match bind_param_kinds params metadata.hm_params_kinds kinds with
    | Some handler_kinds0 -> returns_at_kinds ret result handler_kinds0 handler
    | None -> false)

(** val code_returns_at_kinds : code -> bool **)

let code_returns_at_kinds c =
  match
    bind_param_kinds (code_params c) (code_params_kinds c)
      (my_closure_bound (code_is_my_closure_used c) (code_my_closure c) Value)
  with
  | Some kinds ->
    returns_at_kinds
      (code_return_continuation c)
      (code_result_kinds c) kinds (code_body c)
  | None -> false
