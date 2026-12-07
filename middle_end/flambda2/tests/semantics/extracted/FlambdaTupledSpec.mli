open BinInt
open Datatypes
open FlambdaApplyExpr
open FlambdaCode
open FlambdaFiniteSupportExprSpec
open FlambdaIdentifiers
open FlambdaKind
open FlambdaPrimitive
open FlambdaRenamingSpec
open FlambdaSemanticsCallSpec
open FlambdaTermLanguage

val let_tuple_fields : variable list -> nat -> nat -> simple -> expr -> expr

val inlined_tupled_body : code -> renaming -> apply_expr -> simple -> expr

val inlined_tupled_call : code -> renaming -> apply_expr -> expr
