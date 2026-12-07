open FlambdaApplyExpr
open FlambdaArity
open FlambdaHeapSpec
open FlambdaSemanticsApplyContSpec
open FlambdaSemanticsCallSpec
open FlambdaSemanticsStateSpec
open FlambdaValueSpec

(** val with_extra_args : cont_value -> value list -> cont_value **)

let with_extra_args c extra =
  match extra with [] -> c | _ :: _ -> Extra_args (c, extra)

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
