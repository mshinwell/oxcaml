open BinInt
open BinNums
open FlambdaApplyContExpr
open FlambdaHeapSpec
open FlambdaIdentifiers
open FlambdaSemanticsStateSpec
open FlambdaTermLanguage
open FlambdaValueSpec

val find_arm : coq_Z -> (coq_Z * apply_cont) list -> apply_cont option

val naked_immediate_of_value : value -> coq_Z option

val rule_switch :
  simple ->
  (coq_Z * apply_cont) list ->
  env ->
  cont_env ->
  static_env ->
  heap ->
  read_record ->
  step_result
