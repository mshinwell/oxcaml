open FlambdaHeapSpec
open FlambdaKindModel
open FlambdaModel
open FlambdaValueSpec

type env = (variable * value) list

type cont_value =
  | Closure of
      continuation_handler
      * env
      * (continuation * cont_value) list
      * (continuation * continuation_handler) list
  | Outer of continuation
  | Extra_args of cont_value * value list
  | Over_application of value list * arity * arity * cont_value * cont_value
  | Return_at of flambda_kind list * cont_value

type cont_env = (continuation * cont_value) list

type state =
  { state_expr : expr;
    state_vars : env;
    state_conts : cont_env;
    state_statics : static_env;
    state_heap : heap;
    state_reads : read_record
  }

type step_result =
  | Step of state
  | Exit of continuation * value list * heap * read_record
  | Undefined
