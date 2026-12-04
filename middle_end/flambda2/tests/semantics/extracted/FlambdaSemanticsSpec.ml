open Datatypes
open FlambdaCallSpec
open FlambdaControlFlowSpec
open FlambdaEvalSpec
open FlambdaHeapSpec
open FlambdaKindModel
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
  | Let (x, kind, defining_expr, body) -> (
    match exec_named statics hp rd vars defining_expr with
    | Some p ->
      let p0, rd' = p in
      let v, hp' = p0 in
      if kind_eqb (kind_of_value v) kind
      then
        Step
          { state_expr = body;
            state_vars = (x, v) :: vars;
            state_conts = conts;
            state_statics = statics;
            state_heap = hp';
            state_reads = rd'
          }
      else Undefined
    | None -> Undefined)
  | Let_set_of_closures (bound_vars, function_decls, value_slots, body) -> (
    match function_decls with
    | [] -> Undefined
    | _ :: _ -> (
      match eval_value_slots vars value_slots with
      | Some vs -> (
        match
          bind_params bound_vars (set_closure_values function_decls vs) vars
        with
        | Some vars' ->
          Step
            { state_expr = body;
              state_vars = vars';
              state_conts = conts;
              state_statics = statics;
              state_heap = hp;
              state_reads = rd
            }
        | None -> Undefined)
      | None -> Undefined))
  | Let_static (bindings, body) -> (
    match eval_static_bindings vars bindings statics with
    | Some statics' ->
      Step
        { state_expr = body;
          state_vars = vars;
          state_conts = conts;
          state_statics = statics';
          state_heap = hp;
          state_reads = rd
        }
    | None -> Undefined)
  | Let_cont_non_recursive (k, h, body) ->
    Step
      { state_expr = body;
        state_vars = vars;
        state_conts = (k, Closure (h, vars, conts, [])) :: conts;
        state_statics = statics;
        state_heap = hp;
        state_reads = rd
      }
  | Let_cont_recursive (handlers, body) ->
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
  | Apply ap -> (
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
      | None -> Undefined))
  | Apply_cont ac -> (
    match eval_simples vars ac.ac_args with
    | Some vs -> apply_continuation ac.ac_continuation vs conts statics hp rd
    | None -> Undefined)
  | Switch (scrutinee, arms) -> (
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
    | None -> Undefined)
  | Invalid -> Undefined

(** val run : nat -> state -> step_result **)

let rec run fuel s =
  match fuel with
  | O -> Step s
  | S fuel0 -> ( match step s with Step s' -> run fuel0 s' | x -> x)
