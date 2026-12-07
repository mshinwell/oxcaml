open Datatypes
open FlambdaApplyContExpr
open FlambdaKind
open FlambdaNormaliseSpec
open FlambdaStatedScopeSpec
open FlambdaTermLanguage
open PeanoNat

val tail_args_stated : stated_in_scope -> param_subkind list -> expr -> bool

val inline_tail_conts_kinded : expr -> expr
