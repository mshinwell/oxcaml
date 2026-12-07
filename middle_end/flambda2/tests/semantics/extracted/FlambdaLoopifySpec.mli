open BinPos
open Datatypes
open FlambdaApplyContExpr
open FlambdaApplyExpr
open FlambdaArity
open FlambdaCode
open FlambdaContainerTypesSpec
open FlambdaIdentifiers
open FlambdaTermLanguage
open FlambdaUnusedContsSpec
open List
open ListDef
open PeanoNat

val is_self_tail_call :
  variable -> arity -> continuation -> continuation -> apply_expr -> bool

val loop_calls :
  variable ->
  arity ->
  continuation ->
  continuation ->
  continuation ->
  expr ->
  expr

val loop_calls_in_handler :
  variable ->
  arity ->
  continuation ->
  continuation ->
  continuation ->
  continuation_handler ->
  continuation_handler

val loop_safe :
  variable -> continuation -> continuation -> continuation -> expr -> bool

val loop_safe_handler :
  variable ->
  continuation ->
  continuation ->
  continuation ->
  continuation_handler ->
  bool

val loop_handler : continuation -> code -> continuation_handler

val looped_code : continuation -> code -> code

val loopable : continuation -> code -> bool

val loopify_code : continuation -> code -> code

type loopified = (code_id * continuation) list

val loopify_binding : loopified -> static_binding -> static_binding

val loopify_unit : loopified -> expr -> expr
