open Datatypes
open FlambdaIdentifiers
open FlambdaKind
open FlambdaTermLanguage
open List
open ListDef
open PeanoNat

(** val let_projections : variable -> function_slot -> (variable *
    function_slot) list -> expr -> expr **)

let rec let_projections base base_slot bound body =
  match bound with
  | [] -> body
  | p :: bound0 ->
    let x, slot = p in
    Let
      ( x,
        Value,
        Project_function_slot (base_slot, slot, Var base),
        let_projections base base_slot bound0 body )

(** val let_closures : variable list -> (function_slot * code_id) list ->
    (value_slot * simple) list -> expr -> expr option **)

let let_closures bound_vars function_decls value_slots body =
  match bound_vars with
  | [] -> None
  | x :: bound_vars0 -> (
    match function_decls with
    | [] -> None
    | p :: other_decls ->
      let slot, _ = p in
      if Nat.eqb (length bound_vars0) (length other_decls)
      then
        Some
          (Let
             ( x,
               Value,
               Closure_of_set (slot, function_decls, value_slots),
               let_projections x slot
                 (combine bound_vars0 (map fst other_decls))
                 body ))
      else None)

(** val bind_closures : (function_slot * symbol) list -> (function_slot *
    code_id) list -> (value_slot * simple) list -> static_binding list **)

let bind_closures closure_symbols function_decls value_slots =
  map
    (fun pat ->
      let slot, s = pat in
      Bind_symbol
        ( s,
          Static_const_closure_of_set
            (slot, closure_symbols, function_decls, value_slots) ))
    closure_symbols
