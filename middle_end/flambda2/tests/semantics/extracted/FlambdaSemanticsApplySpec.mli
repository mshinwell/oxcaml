open FlambdaApplyExpr
open FlambdaArity
open FlambdaHeapSpec
open FlambdaSemanticsApplyContSpec
open FlambdaSemanticsCallSpec
open FlambdaSemanticsStateSpec
open FlambdaValueSpec

val with_extra_args : cont_value -> value list -> cont_value

val call_function :
  value ->
  call_kind ->
  value list ->
  arity ->
  arity ->
  cont_value ->
  cont_value ->
  static_env ->
  heap ->
  read_record ->
  step_result

val call_no_callee :
  call_kind ->
  value list ->
  arity ->
  arity ->
  cont_value ->
  cont_value ->
  static_env ->
  heap ->
  read_record ->
  step_result

val rule_apply :
  apply_expr ->
  env ->
  cont_env ->
  static_env ->
  heap ->
  read_record ->
  step_result
