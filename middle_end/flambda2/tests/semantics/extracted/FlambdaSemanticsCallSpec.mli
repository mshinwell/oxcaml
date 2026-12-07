open BinInt
open BinNums
open BinPos
open Datatypes
open FlambdaApplyExpr
open FlambdaArity
open FlambdaBindersSpec
open FlambdaCode
open FlambdaContainerTypesSpec
open FlambdaHeapSpec
open FlambdaIdentifiers
open FlambdaKind
open FlambdaPrimitive
open FlambdaPrimitiveSpec
open FlambdaSemanticsStateSpec
open FlambdaSubkindSpec
open FlambdaTermLanguage
open FlambdaValueSpec
open ListDef
open PeanoNat

val kinds_agree_on_prefix :
  flambda_kind list list -> flambda_kind list list -> bool

val is_one_param_of_kind_value : arity -> bool

val partial_or_over_application : arity -> arity -> arity -> arity -> bool

val call_code :
  value ->
  code ->
  value list ->
  arity ->
  arity ->
  cont_value ->
  cont_value ->
  static_env ->
  heap ->
  read_record ->
  step_result

type call_shape =
  | Full_call of value * code * value list * arity
  | Over_call of value * code * value list * value list * arity * arity
  | Partial_call of value

val tuple_access : nat -> block_access_kind

val tuple_fields_from :
  static_env -> nat -> value -> nat -> nat -> value list option

val tuple_fields : static_env -> nat -> value -> value list option

val detuple :
  static_env -> nat -> value list -> arity -> (value list * arity) option

val arguments_for_code :
  static_env -> code -> value list -> arity -> (value list * arity) option

val shape_of_code_call :
  value -> code -> value list -> arity -> arity -> call_shape option

val code_ids_allow : code_id list option -> code_id -> bool

val known_arity_full : static_env -> code_id -> arity -> bool

val shape_of_closure_call :
  static_env ->
  value ->
  call_kind ->
  value list ->
  arity ->
  arity ->
  call_shape option

val shape_of_call :
  static_env ->
  value ->
  call_kind ->
  value list ->
  arity ->
  arity ->
  call_shape option

val no_closure : value

val shape_of_no_callee_call :
  static_env -> call_kind -> value list -> arity -> call_shape option

val run_call :
  (value -> step_result) ->
  call_shape option ->
  arity ->
  cont_value ->
  cont_value ->
  static_env ->
  heap ->
  read_record ->
  step_result
