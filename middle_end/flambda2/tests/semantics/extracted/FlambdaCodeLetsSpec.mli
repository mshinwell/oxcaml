open FlambdaArity
open FlambdaCode
open FlambdaCodeMetadata
open FlambdaIdentifiers
open FlambdaKind
open FlambdaLoopLetsSpec
open FlambdaNormaliseSpec
open FlambdaTermLanguage
open ListDef

val code_in_scope : variable list -> variable -> code_metadata -> kinds_in_scope

val remove_unused_defined_lets_in_binding : static_binding -> static_binding

val remove_unused_defined_lets_in_code : expr -> expr

val remove_unused_defined_lets_in_code_handler :
  continuation_handler -> continuation_handler
