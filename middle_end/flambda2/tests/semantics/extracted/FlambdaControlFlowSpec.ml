open BinInt
open BinNums
open Datatypes
open FlambdaCallSpec
open FlambdaEvalSpec
open FlambdaHeapSpec
open FlambdaMapSpec
open FlambdaModel
open FlambdaStateSpec
open FlambdaSubkindSpec
open FlambdaValueSpec
open ListDef

(** val resolve : continuation -> cont_env -> cont_value **)

let resolve k conts = match lookup k conts with Some c -> c | None -> Outer k

(** val rec_closures : (continuation * continuation_handler) list -> env ->
    cont_env -> cont_env **)

let rec_closures handlers vars conts =
  map
    (fun pat ->
      let k, h = pat in
      k, Closure (h, vars, conts, handlers))
    handlers

(** val find_arm : coq_Z -> (coq_Z * apply_cont) list -> apply_cont option **)

let rec find_arm i = function
  | [] -> None
  | p :: arms0 ->
    let discriminant, ac = p in
    if Z.eqb i discriminant then Some ac else find_arm i arms0

(** val naked_immediate_of_value : value -> coq_Z option **)

let naked_immediate_of_value = function
  | Value_const c -> ( match c with Naked_immediate i -> Some i | _ -> None)
  | _ -> None

(** val apply_cont_value : cont_value -> value list -> static_env -> heap ->
    read_record -> step_result **)

let rec apply_cont_value c vs statics hp rd =
  match c with
  | Closure (h, def_vars, def_conts, recursive) ->
    let (Handler (params, metadata, handler)) = h in
    if kinds_eqb (map kind_of_value vs) metadata.hm_params_kinds
    then
      if values_of_subkinds statics vs metadata.hm_params_subkinds
      then
        match bind_params params vs def_vars with
        | Some handler_vars ->
          Step
            { state_expr = handler;
              state_vars = handler_vars;
              state_conts =
                app (rec_closures recursive def_vars def_conts) def_conts;
              state_statics = statics;
              state_heap = hp;
              state_reads = rd
            }
        | None -> Undefined
      else Undefined
    else Undefined
  | Outer k -> Exit (k, vs, hp, rd)
  | Extra_args (c0, extra) -> apply_cont_value c0 (app vs extra) statics hp rd
  | Over_application
      (remaining, remaining_arity, return_arity, return_to, exn_to) -> (
    match vs with
    | [] -> Undefined
    | v :: l -> (
      match l with
      | [] ->
        run_call
          (fun partial ->
            apply_cont_value return_to (partial :: []) statics hp rd)
          (shape_of_call statics v Indirect_unknown_arity remaining
             remaining_arity return_arity)
          return_arity return_to exn_to statics hp rd
      | _ :: _ -> Undefined))
  | Return_at (kinds, return_to) ->
    if kinds_eqb (map kind_of_value vs) kinds
    then apply_cont_value return_to vs statics hp rd
    else Undefined

(** val apply_continuation : continuation -> value list -> cont_env ->
    static_env -> heap -> read_record -> step_result **)

let apply_continuation k vs conts statics hp rd =
  apply_cont_value (resolve k conts) vs statics hp rd

(** val rule_let_cont_non_recursive : continuation -> continuation_handler ->
    expr -> env -> cont_env -> static_env -> heap -> read_record -> step_result
    **)

let rule_let_cont_non_recursive k h body vars conts statics hp rd =
  Step
    { state_expr = body;
      state_vars = vars;
      state_conts = (k, Closure (h, vars, conts, [])) :: conts;
      state_statics = statics;
      state_heap = hp;
      state_reads = rd
    }

(** val rule_let_cont_recursive : (continuation * continuation_handler) list ->
    expr -> env -> cont_env -> static_env -> heap -> read_record -> step_result
    **)

let rule_let_cont_recursive handlers body vars conts statics hp rd =
  if handlers_bind_statics handlers
  then Undefined
  else
    Step
      { state_expr = body;
        state_vars = vars;
        state_conts = app (rec_closures handlers vars conts) conts;
        state_statics = statics;
        state_heap = hp;
        state_reads = rd
      }

(** val rule_apply_cont : apply_cont -> env -> cont_env -> static_env -> heap ->
    read_record -> step_result **)

let rule_apply_cont ac vars conts statics hp rd =
  match eval_simples vars ac.ac_args with
  | Some vs -> apply_continuation ac.ac_continuation vs conts statics hp rd
  | None -> Undefined

(** val rule_switch : simple -> (coq_Z * apply_cont) list -> env -> cont_env ->
    static_env -> heap -> read_record -> step_result **)

let rule_switch scrutinee arms vars conts statics hp rd =
  match eval_simple vars scrutinee with
  | Some v -> (
    match naked_immediate_of_value v with
    | Some i -> (
      match find_arm i arms with
      | Some ac ->
        Step
          { state_expr = Apply_cont ac;
            state_vars = vars;
            state_conts = conts;
            state_statics = statics;
            state_heap = hp;
            state_reads = rd
          }
      | None -> Undefined)
    | None -> Undefined)
  | None -> Undefined
