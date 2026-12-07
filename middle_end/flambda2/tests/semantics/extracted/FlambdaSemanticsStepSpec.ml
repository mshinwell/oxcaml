open FlambdaSemanticsApplyContSpec
open FlambdaSemanticsApplySpec
open FlambdaSemanticsInvalidSpec
open FlambdaSemanticsLetContSpec
open FlambdaSemanticsLetSpec
open FlambdaSemanticsStateSpec
open FlambdaSemanticsSwitchSpec
open FlambdaTermLanguage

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
