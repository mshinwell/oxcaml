open BinInt
open BinNums
open Datatypes
open FlambdaCallSpec
open FlambdaEvalSpec
open FlambdaHeapSpec
open FlambdaMapSpec
open FlambdaModel
open FlambdaStateSpec
open FlambdaSubkindSpec
open FlambdaValueSpec
open ListDef

val resolve : continuation -> cont_env -> cont_value

val rec_closures :
  (continuation * continuation_handler) list -> env -> cont_env -> cont_env

val find_arm : coq_Z -> (coq_Z * apply_cont) list -> apply_cont option

val naked_immediate_of_value : value -> coq_Z option

val apply_cont_value :
  cont_value -> value list -> static_env -> heap -> read_record -> step_result

val apply_continuation :
  continuation ->
  value list ->
  cont_env ->
  static_env ->
  heap ->
  read_record ->
  step_result

val rule_let_cont_non_recursive :
  continuation ->
  continuation_handler ->
  expr ->
  env ->
  cont_env ->
  static_env ->
  heap ->
  read_record ->
  step_result

val rule_let_cont_recursive :
  (continuation * continuation_handler) list ->
  expr ->
  env ->
  cont_env ->
  static_env ->
  heap ->
  read_record ->
  step_result

val rule_apply_cont :
  apply_cont ->
  env ->
  cont_env ->
  static_env ->
  heap ->
  read_record ->
  step_result

val rule_switch :
  simple ->
  (coq_Z * apply_cont) list ->
  env ->
  cont_env ->
  static_env ->
  heap ->
  read_record ->
  step_result
