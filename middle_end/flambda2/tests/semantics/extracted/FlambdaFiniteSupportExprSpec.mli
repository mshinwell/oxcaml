open Datatypes
open FlambdaApplyContExpr
open FlambdaApplyExpr
open FlambdaIdentifiers
open FlambdaRenamingSpec
open FlambdaTermLanguage
open ListDef

val rename_simple : renaming -> simple -> simple

val rename_named : renaming -> named -> named

val rename_trap_action : renaming -> trap_action -> trap_action

val rename_apply_cont : renaming -> apply_cont -> apply_cont

val rename_static_const : renaming -> static_const -> static_const

val rename_apply : renaming -> apply_expr -> apply_expr

val rename_expr : renaming -> expr -> expr

val rename_handler : renaming -> continuation_handler -> continuation_handler

val rename_static_binding : renaming -> static_binding -> static_binding

val rename_code : renaming -> code -> code
