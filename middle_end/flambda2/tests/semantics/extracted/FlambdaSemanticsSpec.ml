open Datatypes
open FlambdaCallSpec
open FlambdaControlFlowSpec
open FlambdaEvalSpec
open FlambdaHeapSpec
open FlambdaModel
open FlambdaStateSpec
open FlambdaValueSpec

(** val call_function : value -> call_kind -> value list -> arity -> arity ->
    cont_value -> cont_value -> static_env -> heap -> read_record -> step_result
    **)

let call_function callee kind vs args_arity return_arity return_to exn_to
    statics hp rd =
  run_call
    (fun partial -> apply_cont_value return_to (partial :: []) statics hp rd)
    (shape_of_call statics callee kind vs args_arity return_arity)
    return_arity return_to exn_to statics hp rd

(** val call_no_callee : call_kind -> value list -> arity -> arity -> cont_value
    -> cont_value -> static_env -> heap -> read_record -> step_result **)

let call_no_callee kind vs args_arity return_arity return_to exn_to statics hp
    rd =
  run_call
    (fun _ -> Undefined)
    (shape_of_no_callee_call statics kind vs args_arity)
    return_arity return_to exn_to statics hp rd

(** val rule_apply : apply_expr -> env -> cont_env -> static_env -> heap ->
    read_record -> step_result **)

let rule_apply ap vars conts statics hp rd =
  match ap.ap_callee with
  | Some callee_simple -> (
    match eval_simple vars callee_simple with
    | Some callee -> (
      match eval_simples vars ap.ap_args with
      | Some vs -> (
        match eval_simples vars (exn_extra_simples ap) with
        | Some extra ->
          call_function callee ap.ap_call_kind vs ap.ap_args_arity
            ap.ap_return_arity
            (resolve ap.ap_continuation conts)
            (with_extra_args (resolve ap.ap_exn_continuation conts) extra)
            statics hp rd
        | None -> Undefined)
      | None -> Undefined)
    | None -> Undefined)
  | None -> (
    match eval_simples vars ap.ap_args with
    | Some vs -> (
      match eval_simples vars (exn_extra_simples ap) with
      | Some extra ->
        call_no_callee ap.ap_call_kind vs ap.ap_args_arity ap.ap_return_arity
          (resolve ap.ap_continuation conts)
          (with_extra_args (resolve ap.ap_exn_continuation conts) extra)
          statics hp rd
      | None -> Undefined)
    | None -> Undefined)

(** val rule_invalid : step_result **)

let rule_invalid = Undefined

(** val step : state -> step_result **)

let step s =
  let { state_expr = state_expr0;
        state_vars = vars;
        state_conts = conts;
        state_statics = statics;
        state_heap = hp;
        state_reads = rd
      } =
    s
  in
  match state_expr0 with
  | Let (x, kind, defining_expr, body) ->
    rule_let x kind defining_expr body vars conts statics hp rd
  | Let_set_of_closures (bound_vars, function_decls, value_slots, body) ->
    rule_let_set_of_closures bound_vars function_decls value_slots body vars
      conts statics hp rd
  | Let_static (bindings, body) ->
    rule_let_static bindings body vars conts statics hp rd
  | Let_cont_non_recursive (k, h, body) ->
    rule_let_cont_non_recursive k h body vars conts statics hp rd
  | Let_cont_recursive (handlers, body) ->
    rule_let_cont_recursive handlers body vars conts statics hp rd
  | Apply ap -> rule_apply ap vars conts statics hp rd
  | Apply_cont ac -> rule_apply_cont ac vars conts statics hp rd
  | Switch (scrutinee, arms) ->
    rule_switch scrutinee arms vars conts statics hp rd
  | Invalid -> rule_invalid

(** val run : nat -> state -> step_result **)

let rec run fuel s =
  match fuel with
  | O -> Step s
  | S fuel0 -> ( match step s with Step s' -> run fuel0 s' | x -> x)
