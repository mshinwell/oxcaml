open Datatypes
open FlambdaContainerTypesSpec
open FlambdaIdentifiers
open FlambdaStatedScopeSpec
open FlambdaTermLanguage
open FlambdaUnaliasParamsSpec
open List

val unalias_rec_param :
  stated_in_scope ->
  nat ->
  continuation ->
  continuation_handler ->
  expr ->
  (continuation_handler * expr) option

val unalias_rec_from :
  stated_in_scope ->
  nat ->
  continuation ->
  continuation_handler ->
  expr ->
  continuation_handler * expr

val unalias_rec_params_under : stated_in_scope -> expr -> expr
