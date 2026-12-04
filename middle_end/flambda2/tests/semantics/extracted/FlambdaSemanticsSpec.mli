open Datatypes
open FlambdaCallSpec
open FlambdaControlFlowSpec
open FlambdaEvalSpec
open FlambdaHeapSpec
open FlambdaKindModel
open FlambdaModel
open FlambdaStateSpec
open FlambdaValueSpec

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

val step : state -> step_result

val run : nat -> state -> step_result
