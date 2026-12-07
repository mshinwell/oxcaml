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

(* The guard of the heap that the liftings to symbols ask of a unit.
   It is [free_of_heap_fine]. A unit that passes it, run from the empty
   heap and the empty read record with no variable or continuation bound,
   has the empty heap at every exit; where it passes by
   [expr_free_of_heap], the theorem assumes that the code of the static
   environment passes [statics_free_of_heap]. The README.md of
   middle_end/flambda2/rocq/ explains refinement, exit and read record.

   [expr_free_of_heap] asks that no [Let] of the term, of its handlers or
   of the code that it binds has a primitive of the heap, one that may
   allocate or update a cell. It is a test of the text: it refuses such a
   primitive that no run reaches, and it accepts the other primitives that
   may read a cell (FlambdaHeapLawsSpec.prim_reads_heap).
   [free_of_heap_fine] accepts as well a unit that has no [Apply] and no
   primitive of the heap outside the bodies of its code: a run with no
   continuation bound first enters code at an [Apply], so the run of such a
   unit enters no code.

   The liftings to symbols (FlambdaLiftSpec.v and the three files like it)
   and FlambdaCopyLetsSpec.copy_let_code change nothing in a unit that
   fails the guard. Their statements conclude [refines], which asks equal
   heaps at the two exits, not the relation up to locations of decision
   D40, and a cell that holds at an exit a block which a lifting makes
   static holds the symbol in the unit lifted. The guard is a limit of the
   liftings pending decision D43. Decision D65 is that a verdict may rest
   on a lifting that the second half of [free_of_heap_fine] allows.

   This file is to be reviewed: [expr_free_of_heap], the test;
   [statics_free_of_heap]; [calls_nothing],
   [expr_free_of_heap_outside_code] and [free_of_heap_fine], the guard
   that the liftings ask, with the CR at the last; and the statements.
   The proofs are in FlambdaHeapFreeProofs.v, which needs no review. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaHeapSpec
  FlambdaSemanticsSpec FlambdaNominalSpec.
From OxCamlFlambda2 Require Import FlambdaHeapLawsSpec.
Import ListNotations.

(* ======================================================================== *)
(* The test                                                                 *)
(* ======================================================================== *)

(* No [Let] of the expression has a primitive of the heap
   ([named_changes_heap], FlambdaHeapLawsSpec.v) as its defining
   expression. Handlers, including those of a recursive group, and the
   code that a [Let_static] binds are looked into. *)
Fixpoint expr_free_of_heap (e : expr) : bool :=
  match e with
  | Let _ _ d body => negb (named_changes_heap d) && expr_free_of_heap body
  | Let_set_of_closures _ _ _ body => expr_free_of_heap body
  | Let_static bindings body =>
    forallb binding_free_of_heap bindings && expr_free_of_heap body
  | Let_cont_non_recursive _ h body =>
    handler_free_of_heap h && expr_free_of_heap body
  | Let_cont_recursive handlers body =>
    forallb (fun '(_, h) => handler_free_of_heap h) handlers
    && expr_free_of_heap body
  | Apply _ | Apply_cont _ | Switch _ _ | Invalid => true
  end
with handler_free_of_heap (h : continuation_handler) : bool :=
  match h with
  | Handler _ _ handler => expr_free_of_heap handler
  end
with binding_free_of_heap (binding : static_binding) : bool :=
  match binding with
  | Bind_code _ c => code_free_of_heap c
  | Bind_deleted_code _ | Bind_symbol _ _ => true
  end
with code_free_of_heap (c : code) : bool :=
  match c with
  | Code _ _ _ _ _ body => expr_free_of_heap body
  end.

(* Every piece of code that the static environment binds passes
   [code_free_of_heap]; what it binds its symbols to is not looked at. *)
Definition statics_free_of_heap (statics : static_env) : bool :=
  forallb (fun '(_, c) => code_free_of_heap c) (static_code statics).

(* ======================================================================== *)
(* A unit whose own run enters no code                                      *)
(* ======================================================================== *)

(* The expression, its handlers included, has no [Apply]; the code that a
   [Let_static] binds is not looked into. *)
Fixpoint calls_nothing (e : expr) : bool :=
  match e with
  | Let _ _ _ body | Let_set_of_closures _ _ _ body => calls_nothing body
  | Let_static _ body => calls_nothing body
  | Let_cont_non_recursive _ h body =>
    handler_calls_nothing h && calls_nothing body
  | Let_cont_recursive handlers body =>
    forallb (fun '(_, h) => handler_calls_nothing h) handlers
    && calls_nothing body
  | Apply _ => false
  | Apply_cont _ | Switch _ _ | Invalid => true
  end
with handler_calls_nothing (h : continuation_handler) : bool :=
  match h with
  | Handler _ _ handler => calls_nothing handler
  end.

(* [expr_free_of_heap] with every static binding counted as passing:
   the code that a [Let_static] binds is not looked into. *)
Fixpoint expr_free_of_heap_outside_code (e : expr) : bool :=
  match e with
  | Let _ _ d body =>
    negb (named_changes_heap d) && expr_free_of_heap_outside_code body
  | Let_set_of_closures _ _ _ body => expr_free_of_heap_outside_code body
  | Let_static _ body => expr_free_of_heap_outside_code body
  | Let_cont_non_recursive _ h body =>
    handler_free_of_heap_outside_code h
    && expr_free_of_heap_outside_code body
  | Let_cont_recursive handlers body =>
    forallb (fun '(_, h) => handler_free_of_heap_outside_code h) handlers
    && expr_free_of_heap_outside_code body
  | Apply _ | Apply_cont _ | Switch _ _ | Invalid => true
  end
with handler_free_of_heap_outside_code (h : continuation_handler) : bool :=
  match h with
  | Handler _ _ handler => expr_free_of_heap_outside_code handler
  end.

(* CR mshinwell: [free_of_heap_fine] accepts a unit that has a
   primitive of the heap in the body of a function, where the unit has
   no [Apply] outside the bodies of its code. Its statement is true
   ([free_of_heap_fine_exits_empty_statement]): the run of such a unit
   enters no code, so it executes no such primitive. What is given
   away is not in the statement. The statements of the liftings are of
   the unit's own run, and for a unit whose run enters no code they
   say nothing of the bodies of its functions, with this guard or
   with the one before it. [expr_free_of_heap] is of the text of all
   the code of the unit, entered or not: with it a lifting is made,
   and a verdict may rest on it, only in a unit whose code has no
   primitive of the heap. The finer guard asks that only of a unit
   that has an [Apply] outside the bodies of its code. So a module
   of a library that has none, and no primitive of the heap outside
   those bodies, passes the guard though its functions store in
   cells; where the other checks of a lifting pass it may be lifted,
   and a verdict may rest on that lifting, on a run that calls none
   of those functions. The other answer is to keep
   [expr_free_of_heap] as the guard: no such lifting is then made,
   and a pair that needs it stays not validated unless another
   comparison succeeds, with the second check of
   FlambdaValidateRelatedSpec.v, which makes the liftings without the
   guard, for what it accepts. Decision D65: yes, provisionally, by
   the human on 18 November 2026; to be come back to. *)

(* The guard that the liftings ask: the unit has no primitive of the heap,
   or it has no [Apply] and no primitive of the heap outside the bodies of
   its code. *)
Definition free_of_heap_fine (e : expr) : bool :=
  expr_free_of_heap e
  || (calls_nothing e && expr_free_of_heap_outside_code e).

(* ======================================================================== *)
(* The statements                                                           *)
(* ======================================================================== *)

(* A unit that passes the test, run from the empty heap with no variable
   or continuation bound, under a static environment whose code passes
   it, has the empty heap at every exit. The empty static environment and
   [imports_statics] (FlambdaImportsSpec.v) bind no code. *)
Definition free_of_heap_exits_empty_statement : Prop :=
  ∀ (e : expr) (statics : static_env) (k : continuation) (vs : list value)
    (hp : heap),
    expr_free_of_heap e = true ->
    statics_free_of_heap statics = true ->
    behaves (State e [] [] statics empty_heap no_reads) (Exits k vs hp) ->
    hp = empty_heap.

(* A unit that has no [Apply] and no primitive of the heap outside the
   bodies of its code, run in the same way under any static environment,
   has the empty heap at every exit. *)
Definition calls_nothing_exits_empty_statement : Prop :=
  ∀ (e : expr) (statics : static_env) (k : continuation) (vs : list value)
    (hp : heap),
    calls_nothing e = true ->
    expr_free_of_heap_outside_code e = true ->
    behaves (State e [] [] statics empty_heap no_reads) (Exits k vs hp) ->
    hp = empty_heap.

(* [free_of_heap_exits_empty_statement] for [free_of_heap_fine]. It asks
   that the code of the static environment passes the test only where the
   unit passes [expr_free_of_heap]. *)
Definition free_of_heap_fine_exits_empty_statement : Prop :=
  ∀ (e : expr) (statics : static_env) (k : continuation) (vs : list value)
    (hp : heap),
    free_of_heap_fine e = true ->
    (expr_free_of_heap e = true -> statics_free_of_heap statics = true) ->
    behaves (State e [] [] statics empty_heap no_reads) (Exits k vs hp) ->
    hp = empty_heap.

(* The test commutes with renaming: no name is looked at. *)
Definition expr_free_of_heap_rename_statement : Prop :=
  ∀ (r : renaming) (e : expr),
    expr_free_of_heap (rename_expr r e) = expr_free_of_heap e.

(* [calls_nothing], [expr_free_of_heap_outside_code] and
   [free_of_heap_fine] commute with renaming too. *)
Definition calls_nothing_rename_statement : Prop :=
  ∀ (r : renaming) (e : expr),
    calls_nothing (rename_expr r e) = calls_nothing e.

Definition expr_free_of_heap_outside_code_rename_statement : Prop :=
  ∀ (r : renaming) (e : expr),
    expr_free_of_heap_outside_code (rename_expr r e)
    = expr_free_of_heap_outside_code e.

Definition free_of_heap_fine_rename_statement : Prop :=
  ∀ (r : renaming) (e : expr),
    free_of_heap_fine (rename_expr r e) = free_of_heap_fine e.
