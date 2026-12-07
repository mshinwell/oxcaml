(******************************************************************************
 *                                  OxCaml                                    *
 * -------------------------------------------------------------------------- *
 *                               MIT License                                  *
 *                                                                            *
 * Copyright (c) 2026 Jane Street Group LLC                                   *
 * opensource-contacts@janestreet.com                                         *
 *                                                                            *
 * Permission is hereby granted, free of charge, to any person obtaining a    *
 * copy of this software and associated documentation files (the "Software"), *
 * to deal in the Software without restriction, including without limitation  *
 * the rights to use, copy, modify, merge, publish, distribute, sublicense,   *
 * and/or sell copies of the Software, and to permit persons to whom the      *
 * Software is furnished to do so, subject to the following conditions:       *
 *                                                                            *
 * The above copyright notice and this permission notice shall be included    *
 * in all copies or substantial portions of the Software.                     *
 *                                                                            *
 * THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR *
 * IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,   *
 * FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL    *
 * THE AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER *
 * LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING    *
 * FROM, OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER        *
 * DEALINGS IN THE SOFTWARE.                                                  *
 ******************************************************************************)

(* A unit refines the result of removing unused static bindings from its head.

   This file is to be reviewed: [head_statics_removable] and what it
   is made of ([head_bindings], [under_head], [static_const_total],
   [removed_binding_total], [kept_code_binds_only_kept]), and
   [add_head_tables], which are extracted and run by the validation of
   middle_end/flambda2/tests/semantics/; [head_free_in]; and the six
   statements.

   [drop_head_statics] is FlambdaUnusedStaticsSpec.drop_statics under
   checks for which the term refines its result, as a rewrite of the term
   after must. The validation needs it there: once it has inlined, in both
   terms, a call that Simplify left, the term after still binds code and a
   closure that the term before does not. The checks ask that each symbol
   removed is bound to a constant that has a value whatever the environment,
   that the groups at the head bind each name once, and that neither the
   term under them nor the code that they keep binds a name removed.

   The term refines the result of [drop_head_statics] when each runs on its
   own; two more statements allow a static environment, a heap and
   continuations, under conditions on them. [add_head_tables] binds tables
   that the caller gives at the head of the term before, where checks of the
   same kind pass, so that a rewrite that makes a load from a lookup table of
   Simplify (simplify/simplify_switch_expr.ml) finds the table bound. Its
   result refines the term when each runs on its own, and, under conditions,
   under continuations and from the imports of a unit.

   The README.md of middle_end/flambda2/rocq/ explains the terms refinement,
   run on its own, and the term before and after. The proofs are in
   FlambdaUnusedHeadStaticsProofs.v, which needs no review. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaContainerTypesSpec
  FlambdaSemanticsSpec FlambdaWellFormedSpec FlambdaNormaliseSpec
  FlambdaUnusedStaticsSpec FlambdaLiftSpec FlambdaImportsSpec.
Import ListNotations.

(* ======================================================================== *)
(* The head of a unit                                                       *)
(* ======================================================================== *)

(* The bindings of the groups of static bindings that a term begins
   with, in their order, and the term under those groups. *)
Fixpoint head_bindings (e : expr) : list static_binding :=
  match e with
  | Let_static bindings body => bindings ++ head_bindings body
  | Let _ _ _ _ | Let_set_of_closures _ _ _ _ | Let_cont_non_recursive _ _ _
  | Let_cont_recursive _ _ | Apply _ | Apply_cont _ | Switch _ _ | Invalid => []
  end.

Fixpoint under_head (e : expr) : expr :=
  match e with
  | Let_static _ body => under_head body
  | Let _ _ _ _ | Let_cont_non_recursive _ _ _ | Let_cont_recursive _ _
  | Let_set_of_closures _ _ _ _ => e
  | Apply _ | Apply_cont _ | Switch _ _ | Invalid => e
  end.

(* ======================================================================== *)
(* Constants that have a value whatever the environment                     *)
(* ======================================================================== *)

(* Every value slot holds a symbol or a constant ([plain_simple],
   FlambdaLiftSpec.v). *)
Definition value_slots_plain (slots : list (value_slot * simple)) : bool :=
  forallb (fun slot => plain_simple (snd slot)) slots.

(* A constant that has a value whatever the environment: no simple in it is
   a variable, and a closure of a set is at a function slot that its set
   declares. *)
Definition static_const_total (const : static_const) : bool :=
  match const with
  | Static_const_set_of_closures _ slots => value_slots_plain slots
  | Static_const_closure_of_set slot _ decls slots =>
    match lookup slot decls with
    | Some _ => value_slots_plain slots
    | None => false
    end
  | Static_const_block _ fields => forallb plain_simple fields
  | Static_const_immutable_value_array elements =>
    forallb plain_simple elements
  | Static_const_boxed_number contents => plain_simple contents
  | Static_const_immutable_string _ => true
  end.

(* A binding of code, or of a symbol that is kept or whose constant has a
   value whatever the environment. *)
Definition removed_binding_total (D : dropped) (binding : static_binding)
    : bool :=
  match binding with
  | Bind_code _ _ | Bind_deleted_code _ => true
  | Bind_symbol s const => symbol_kept D s || static_const_total const
  end.

(* Code that is kept has a body that binds none of the names removed. *)
Definition kept_code_binds_only_kept (D : dropped) (binding : static_binding)
    : bool :=
  match binding with
  | Bind_code id c => negb (code_kept D id) || code_binds_only_kept D c
  | Bind_deleted_code _ | Bind_symbol _ _ => true
  end.

(* ======================================================================== *)
(* The removal                                                              *)
(* ======================================================================== *)

(* The checks: nothing refers to a name removed outside the bindings that go
   ([expr_avoids]); nothing under the groups at the head, and no code that
   they keep, binds a name removed; those groups bind each symbol and each
   code id once; and each symbol removed is bound to a constant that has a
   value whatever the environment. *)
Definition head_statics_removable (D : dropped) (e : expr) : bool :=
  expr_avoids D e
  && binds_only_kept D (under_head e)
  && forallb (kept_code_binds_only_kept D) (head_bindings e)
  && distinct (flat_map symbols_of_binding (head_bindings e))
  && distinct (flat_map code_ids_of_binding (head_bindings e))
  && forallb (removed_binding_total D) (head_bindings e).

(* FlambdaUnusedStaticsSpec.drop_statics under the checks. The caller
   chooses which names to remove, and a wrong choice is refused. *)
Definition drop_head_statics (D : dropped) (e : expr) : option expr :=
  if head_statics_removable D e then drop_statics D e else None.

(* ======================================================================== *)
(* The statement                                                            *)
(* ======================================================================== *)

(* The term refines its result, each run on its own. With
   [drop_statics_program_refines_statement] (FlambdaUnusedStaticsSpec.v),
   each of the two refines the other. *)
Definition drop_head_statics_program_refines_statement : Prop :=
  ∀ (D : dropped) (e e' : expr),
    drop_head_statics D e = Some e' -> program_refines e' e.

(* ======================================================================== *)
(* Tables bound at the head                                                 *)
(* ======================================================================== *)

(* A table is a symbol with the elements of an immutable array.
   [table_binding] binds the symbol to the array, and [tables_dropped]
   names the symbols of the tables as the names to remove. *)
Definition table_binding (table : symbol * list simple) : static_binding :=
  Bind_symbol (fst table) (Static_const_immutable_value_array (snd table)).

Definition tables_dropped (tables : list (symbol * list simple)) : dropped :=
  Dropped (map fst tables) [].

(* Every element of every table is a constant or a symbol. *)
Definition tables_plain (tables : list (symbol * list simple)) : bool :=
  forallb (fun table => forallb plain_simple (snd table)) tables.

(* The term under one group that binds the tables given, if every element is
   a constant or a symbol and the checks for removing exactly their symbols
   pass on the larger term ([head_statics_removable]). Otherwise, and if no
   table is given, the term as it is. *)
Definition add_head_tables (tables : list (symbol * list simple)) (e : expr)
    : expr :=
  match tables with
  | [] => e
  | _ :: _ =>
    let e' := Let_static (map table_binding tables) e in
    if tables_plain tables && head_statics_removable (tables_dropped tables) e'
    then e'
    else e
  end.

(* The result refines the term, each run on its own. *)
Definition add_head_tables_program_refines_statement : Prop :=
  ∀ (tables : list (symbol * list simple)) (e : expr),
    program_refines e (add_head_tables tables e).

(* ======================================================================== *)
(* From a static environment that binds something                           *)
(* ======================================================================== *)

(* The static environment binds no symbol and no code id that the groups at
   the head of the term bind. Binding a name that is bound already is
   undefined (FlambdaSemanticsLetSpec.eval_static_bindings). *)
(* CR-someday mshinwell: [head_free_in] also excludes a head name that is
   bound already where both terms keep its binding, so that both are
   undefined. *)
Definition head_free_in (statics : static_env) (e : expr) : bool :=
  forallb (fun s => negb (is_bound s (static_values statics)))
    (flat_map symbols_of_binding (head_bindings e))
  && forallb (fun id => negb (is_bound id (static_code statics)))
       (flat_map code_ids_of_binding (head_bindings e)).

(* The term refines its result, each run with no variable and no
   continuation in scope, from one static environment and one heap. The
   names removed occur in nothing that the static environment holds and in
   no value of a cell, and the static environment binds no name of the head
   of the term. *)
Definition drop_head_statics_refines_from_statement : Prop :=
  ∀ (D : dropped) (e e' : expr) (statics : static_env) (hp : heap)
    (rd : read_record),
    drop_head_statics D e = Some e' ->
    statics_free_of D statics = true ->
    (* CR-someday mshinwell: The premise [heap_free_of] leaves out heaps in
       which a value mentions a name to remove. The proof uses it; it is not
       known whether it is needed here or in the two statements below. *)
    heap_free_of D hp = true ->
    head_free_in statics e = true ->
    refines (State e' [] [] statics hp rd) (State e [] [] statics hp rd).

(* The same under continuations, where the names removed occur in nothing
   that the continuations hold either ([envs_free_of]). The statement above
   is this one with no continuation. *)
Definition drop_head_statics_refines_under_statement : Prop :=
  ∀ (D : dropped) (e e' : expr) (conts : cont_env) (statics : static_env)
    (hp : heap) (rd : read_record),
    drop_head_statics D e = Some e' ->
    (* CR-someday mshinwell: The premise [envs_free_of] of the removal under
       continuations also excludes a handler that refers to a name removed
       without binding it. *)
    envs_free_of D [] conts statics = true ->
    heap_free_of D hp = true ->
    head_free_in statics e = true ->
    refines (State e' [] conts statics hp rd) (State e [] conts statics hp rd).

(* The result of [add_head_tables] refines the term, each run with no
   variable in scope, where the symbols of the tables occur in nothing that
   the continuations, the static environment and the heap hold, and the
   static environment binds no name of the head of the result. *)
Definition add_head_tables_refines_under_statement : Prop :=
  ∀ (tables : list (symbol * list simple)) (e : expr) (conts : cont_env)
    (statics : static_env) (hp : heap) (rd : read_record),
    (* CR-someday mshinwell: The premises of the tables under continuations
       restrict the run even where [add_head_tables] leaves the term as it
       is and the two states are the same. *)
    envs_free_of (tables_dropped tables) [] conts statics = true ->
    heap_free_of (tables_dropped tables) hp = true ->
    head_free_in statics (add_head_tables tables e) = true ->
    refines (State e [] conts statics hp rd)
      (State (add_head_tables tables e) [] conts statics hp rd).

(* The same of a unit run from its imports ([unit_refines]), where no import
   is a name that the groups at the head of the result bind.
   [static_names_free_in] of the result implies that premise
   (FlambdaValidateImportsSpec.static_names_free_in_head_statement). *)
Definition add_head_tables_refines_imports_statement : Prop :=
  ∀ (imports : list (symbol * import_class))
    (tables : list (symbol * list simple)) (e : expr),
    head_free_in (imports_statics imports) (add_head_tables tables e) = true ->
    unit_refines imports e (add_head_tables tables e).
