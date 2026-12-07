open FlambdaHeapSpec
open FlambdaKindModel
open FlambdaMapSpec
open FlambdaModel
open FlambdaValueSpec
open List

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

val eval_simple : env -> simple -> value option

val eval_simples : env -> simple list -> value list option

val bind_params : variable list -> value list -> env -> env option

val binding_binds : static_binding -> bool

val binds_statics : expr -> bool

val handler_binds_statics : continuation_handler -> bool

val handlers_bind_statics : (continuation * continuation_handler) list -> bool
