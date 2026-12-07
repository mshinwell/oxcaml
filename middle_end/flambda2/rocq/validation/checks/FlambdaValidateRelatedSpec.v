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

(* A second check of a unit, for the units whose exits a lifting changes.

   A lifting binds a value that the unit makes to a symbol, and gives the
   symbol where the unit gave the value (FlambdaLiftSpec.lift_named).
   As [refines] asks of two exits the same values and the same heap,
   [validate_unit] (FlambdaValidateSpec.v) makes a lifting only in a term
   that passes a test of its exits (FlambdaLiftSpec.exits_plain_fine) and
   one of the heap (FlambdaHeapFreeSpec.free_of_heap_fine). The check here
   compares the lifted terms as [validate_unit] does, but makes the
   liftings without either test ([with_lifting_observed]). Instead of
   [refines], one statement concludes [refines_under_observers], which runs
   the units under the same observers, and the other [refines_world] at
   [worlds_observed], which compares the worlds of their exits. The
   observers there project none of the value slots given. What a verdict
   on such a unit is to mean is open (decision D43); the other form would
   relate the values of the two exits and every entry of their heaps
   structurally. The test tool asks the check only of a unit that
   [validate_unit] does not validate, and such a unit stays not validated.

   The units are run from the static environment of their imports. The
   check tests that this environment binds no name that the liftings and
   their normalisation bind, nor one bound at the head of the unit after
   where bindings are removed from it; the second comparison also tests the
   terms it compares. It asks that the code of both units is closed, which
   [under_observers_worlds_statement] needs.

   This file is to be reviewed: the definitions and the statements. The
   README.md of middle_end/flambda2/rocq/ explains the terms used here. The
   proofs are in FlambdaValidateRelatedProofs.v, which needs no review. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaSemanticsSpec
  FlambdaBindersSpec FlambdaCompareSpec FlambdaCompareOrderSpec
  FlambdaNormaliseSpec
  FlambdaStaticsOrderSpec FlambdaUnusedStaticsSpec
  FlambdaUnusedHeadStaticsSpec FlambdaUnusedSlotsSpec FlambdaLoopifySpec
  FlambdaLiftSpec FlambdaKnownSlotsSpec
  FlambdaFloatCodeSpec FlambdaStubCallsSpec FlambdaNeverReturnsSpec
  FlambdaValidateSpec FlambdaImportsSpec FlambdaValidateImportsSpec
  FlambdaExitWorldSpec FlambdaRunUnderSpec FlambdaObserversSpec
  FlambdaLiftObservedSpec.
Import ListNotations.

(* ======================================================================== *)
(* The lifted term                                                          *)
(* ======================================================================== *)

(* This is [lifted_in_turn] (FlambdaValidateSpec.v) with each lifting made by
   [with_lifting_observed], without the test of the exits and that of the
   heap. It ends as [lifted_in_turn] does. *)
Fixpoint lifted_in_turn_observed (rounds : nat) (avoid : list continuation)
    (Ls : list lifting) (kept : list code_id) (e : expr) : expr :=
  match Ls with
  | [] => demote_and_tidy_known rounds (read_known_slots_anywhere e)
  | L :: Ls =>
    lifted_in_turn_observed rounds avoid Ls kept
      (normalise_lifted_own (made_closures_called L) (own_closures_known L)
         rounds avoid kept (with_lifting_observed L e))
  end.

(* This is what [with_lifting_observed_refines_statement] asks of the static
   environment: that it binds no name that the term binds after the first,
   the second and the third lifting, nor one that the result binds. *)
Definition lifting_observed_free_in (statics : static_env) (L : lifting)
    (e : expr) : bool :=
  let at_head := to_head_observed L e in
  let out_of_code := out_of_code_observed L at_head in
  let lifted := lets_observed L out_of_code in
  static_names_free_in statics at_head
  && static_names_free_in statics out_of_code
  && static_names_free_in statics lifted
  && static_names_free_in statics (with_lifting_observed L e).

(* This asks [lifting_observed_free_in] and [normalise_lifted_own_free_in]
   at each lifting, and after the last, [demote_and_tidy_known_free_in] of
   the term with its known value slots read. *)
Fixpoint lifted_observed_free_in (statics : static_env) (rounds : nat)
    (avoid : list continuation) (Ls : list lifting) (kept : list code_id)
    (e : expr) : bool :=
  match Ls with
  | [] =>
    demote_and_tidy_known_free_in statics rounds (read_known_slots_anywhere e)
  | L :: Ls =>
    lifting_observed_free_in statics L e
    && normalise_lifted_own_free_in statics (made_closures_called L)
         (own_closures_known L) rounds avoid kept
         (with_lifting_observed L e)
    && lifted_observed_free_in statics rounds avoid Ls kept
         (normalise_lifted_own (made_closures_called L)
            (own_closures_known L) rounds avoid kept
            (with_lifting_observed L e))
  end.

(* ======================================================================== *)
(* The check                                                                *)
(* ======================================================================== *)

Inductive related_validation : Type :=
  | Related_once_lifted
  | Not_related.

(* The check compares the unit before, prepared as [validate_unit] does it
   and lifted by [lifted_in_turn_observed], with the unit after, normalised
   as [validate_unit] does it, by [expr_says_at_least] as it does. *)
Definition validate_unit_related (imports : list (symbol * import_class))
    (rounds : nat) (unused : dropped) (slots : list value_slot)
    (G : loopified) (Ls : list lifting) (kept : list code_id)
    (before after : expr) : related_validation :=
  let statics := imports_statics imports in
  let source :=
    loopify_unit G (cut_returns [] (demote_full_stub_calls before))
  in
  let tidied := tidied_after rounds (normalise_after rounds kept after) in
  let taken := negb (keeps_a_return tidied) in
  let target := without_head_statics unused tidied in
  let lifted :=
    without_statics unused
      (without_slots slots
         (tidied_before rounds
            (with_returns taken
               (lifted_in_turn_observed rounds (unit_continuations Ls) Ls
                  kept source))))
  in
  if
    code_closed before
    && code_closed after
    && head_removal_free_in statics unused tidied
    && lifted_observed_free_in statics rounds (unit_continuations Ls) Ls kept
         source
    && (expr_says_at_least [] []
          (order_statics_as (float_code (with_code_first target))
             (float_code lifted))
          (float_code (with_code_first target))
        || statics_first_free_in statics Ls target
           && statics_first_free_in statics Ls lifted
           && expr_says_at_least [] []
                (order_statics_as (with_statics_first Ls target)
                   (with_statics_first Ls lifted))
                (with_statics_first Ls target))
  then Related_once_lifted
  else Not_related.

(* ======================================================================== *)
(* The statements                                                           *)
(* ======================================================================== *)

(* If the check accepts, the two units, run from the static environment of
   the imports under any one continuation environment of observers that
   project none of the value slots given, come to results that
   [observed_refines] relates. *)
Definition validate_unit_related_under_observers_statement : Prop :=
  ∀ (imports : list (symbol * import_class)) (rounds : nat)
    (unused : dropped) (slots : list value_slot) (G : loopified)
    (Ls : list lifting) (kept : list code_id) (before after : expr),
    validate_unit_related imports rounds unused slots G Ls kept before after
    = Related_once_lifted ->
    refines_under_observers slots (imports_statics imports) empty_heap no_reads
      before after.

(* If the check accepts, the units run on their own from their imports are
   related by [refines_world] at [worlds_observed]: in particular, the unit
   after exits or goes wrong only if the unit before exits or goes wrong. *)
Definition validate_unit_related_sound_statement : Prop :=
  ∀ (imports : list (symbol * import_class)) (rounds : nat)
    (unused : dropped) (slots : list value_slot) (G : loopified)
    (Ls : list lifting) (kept : list code_id) (before after : expr),
    validate_unit_related imports rounds unused slots G Ls kept before after
    = Related_once_lifted ->
    refines_world (worlds_observed slots)
      (State before [] [] (imports_statics imports) empty_heap no_reads)
      (State after [] [] (imports_statics imports) empty_heap no_reads).
