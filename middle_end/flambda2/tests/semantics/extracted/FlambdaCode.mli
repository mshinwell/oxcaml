open Datatypes
open FlambdaArity
open FlambdaCodeMetadata
open FlambdaIdentifiers
open FlambdaKind
open FlambdaTermLanguage
open ListDef

val code_params : code -> variable list

val code_my_closure : code -> variable

val code_return_continuation : code -> continuation

val code_exn_continuation : code -> continuation

val code_params_arity : code -> arity

val code_result_arity : code -> arity

val code_is_tupled : code -> bool

val code_is_stub : code -> bool

val code_is_my_closure_used : code -> bool

val my_closure_bound : bool -> variable -> 'a1 -> (variable * 'a1) list

val code_bound_variables : code -> variable list

val code_params_kinds : code -> flambda_kind list

val code_result_kinds : code -> flambda_kind list

val code_params_subkinds : code -> param_subkind list

val code_body : code -> expr
