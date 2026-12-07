open Datatypes
open FlambdaBindersSpec
open FlambdaHeapSpec
open FlambdaIdentifiers
open FlambdaSemanticsStateSpec
open FlambdaTermLanguage
open FlambdaValueSpec
open ListDef

(** val rec_closures : (continuation * continuation_handler) list -> env ->
    cont_env -> cont_env **)

let rec_closures handlers vars conts =
  map
    (fun pat ->
      let k, h = pat in
      k, Closure (h, vars, conts, handlers))
    handlers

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
