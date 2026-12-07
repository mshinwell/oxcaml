open Datatypes
open FlambdaBindersSpec
open FlambdaHeapSpec
open FlambdaIdentifiers
open FlambdaSemanticsStateSpec
open FlambdaTermLanguage
open FlambdaValueSpec
open ListDef

val rec_closures :
  (continuation * continuation_handler) list -> env -> cont_env -> cont_env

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
