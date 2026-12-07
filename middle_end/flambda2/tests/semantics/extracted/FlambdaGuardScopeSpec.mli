open Datatypes
open FlambdaBindersSpec
open FlambdaContainerTypesSpec
open FlambdaTermLanguage

val scope_kept : expr -> expr -> bool

val guard_scope : (expr -> expr) -> expr -> expr
