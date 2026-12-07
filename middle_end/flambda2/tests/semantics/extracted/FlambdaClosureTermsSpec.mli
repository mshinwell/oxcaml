open Datatypes
open FlambdaIdentifiers
open FlambdaKind
open FlambdaTermLanguage
open List
open ListDef
open PeanoNat

val let_projections :
  variable -> function_slot -> (variable * function_slot) list -> expr -> expr

val let_closures :
  variable list ->
  (function_slot * code_id) list ->
  (value_slot * simple) list ->
  expr ->
  expr option

val bind_closures :
  (function_slot * symbol) list ->
  (function_slot * code_id) list ->
  (value_slot * simple) list ->
  static_binding list
