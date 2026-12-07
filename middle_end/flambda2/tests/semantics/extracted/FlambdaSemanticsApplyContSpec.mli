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

val resolve : continuation -> cont_env -> cont_value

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

val rule_apply_cont :
  apply_cont ->
  env ->
  cont_env ->
  static_env ->
  heap ->
  read_record ->
  step_result
