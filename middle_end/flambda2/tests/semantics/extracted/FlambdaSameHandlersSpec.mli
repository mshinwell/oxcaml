open BinPos
open Datatypes
open FlambdaApplyContExpr
open FlambdaCompareSpec
open FlambdaContainerTypesSpec
open FlambdaIdentifiers
open FlambdaNormaliseSpec
open FlambdaPrimitive
open FlambdaTermLanguage
open FlambdaUnusedContsSpec
open List
open ListDef

val may_be_static : named -> bool

val straight : nat -> expr -> bool

val sharable : continuation_handler -> bool

val handler_params : continuation_handler -> variable list

val same_handler :
  continuation_handler ->
  variable list ->
  continuation list ->
  continuation_handler ->
  bool

val share_with :
  continuation ->
  continuation_handler ->
  variable list ->
  continuation list ->
  expr ->
  expr

val share_handlers : expr -> expr
