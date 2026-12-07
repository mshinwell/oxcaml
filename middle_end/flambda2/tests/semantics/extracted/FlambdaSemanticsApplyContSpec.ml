open Datatypes
open FlambdaApplyContExpr
open FlambdaApplyExpr
open FlambdaContainerTypesSpec
open FlambdaHeapSpec
open FlambdaIdentifiers
open FlambdaKind
open FlambdaSemanticsCallSpec
open FlambdaSemanticsLetContSpec
open FlambdaSemanticsStateSpec
open FlambdaSubkindSpec
open FlambdaTermLanguage
open FlambdaValueSpec
open ListDef

(** val resolve : continuation -> cont_env -> cont_value **)

let resolve k conts = match lookup k conts with Some c -> c | None -> Outer k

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

(** val rule_apply_cont : apply_cont -> env -> cont_env -> static_env -> heap ->
    read_record -> step_result **)

let rule_apply_cont ac vars conts statics hp rd =
  match eval_simples vars ac.ac_args with
  | Some vs -> apply_continuation ac.ac_continuation vs conts statics hp rd
  | None -> Undefined
