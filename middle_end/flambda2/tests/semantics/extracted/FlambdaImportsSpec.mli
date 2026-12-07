open Datatypes
open FlambdaContainerTypesSpec
open FlambdaIdentifiers
open FlambdaTermLanguage
open FlambdaValueSpec
open FlambdaWellFormedSpec
open List
open ListDef

val imports_statics : (symbol * import_class) list -> static_env

val static_names_free_in : static_env -> expr -> bool
