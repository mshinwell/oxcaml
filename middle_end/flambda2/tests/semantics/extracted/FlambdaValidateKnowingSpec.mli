open Datatypes
open FlambdaEnvAliasesFollowSpec
open FlambdaIdentifiers
open FlambdaLiftSpec
open FlambdaLoopifySpec
open FlambdaNormaliseSpec
open FlambdaTermLanguage
open FlambdaUnusedStaticsSpec
open FlambdaValidateSpec
open ListDef

val follow_aliases_knowing : expr -> expr

val knowing_round : (expr -> expr) -> expr -> expr

val normalise_knowing : (expr -> expr) -> nat -> expr -> expr

val validate_unit_knowing :
  nat ->
  dropped ->
  value_slot list ->
  loopified ->
  lifting list ->
  code_id list ->
  expr ->
  expr ->
  validation
