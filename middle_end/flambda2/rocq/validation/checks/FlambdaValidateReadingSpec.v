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


(* The validation of a unit with the known arrays of the term before folded.

   This file is to be reviewed: [read_arrays_in_code], [read_arrays],
   [normalise_before_avoiding], [reading_round], [normalise_reading],
   [before_read], [validate_unit_reading] and
   [validate_unit_knowing_reading], which are extracted and run by
   the validation of middle_end/flambda2/tests/semantics/; and the
   statements.

   [load_known_arrays] (FlambdaArrayLoadSpec.v) folds the immutable arrays
   that a term makes or binds to a symbol: the length of one becomes a
   constant where it fits a tagged immediate, and a load from one at a
   constant tagged index becomes the element there, where it is known. The
   fold refines but is not an equivalence, so it is for the term before only.
   The validation may inline calls on both sides and so bring an array and
   its load together; a fold in the rounds of [validate_unit]
   (FlambdaValidateSpec.v) would then change the term before only, and
   units that it accepts would be refused.

   [normalise_reading] applies rounds of [reading_round] to the term before;
   each makes the loops of the term, normalises it as [validate_unit] does and
   folds. [validate_unit_reading] and [validate_unit_knowing_reading] are
   [validate_unit] and [validate_unit_knowing] of the term so normalised and
   the term after. As [normalise_reading] refines the term before, every
   verdict but [Not_validated] gives refinement of the unit run on its own, and
   one that the test of FlambdaValidateImportsSpec.v accepts gives refinement
   of the unit run from its imports. A caller asks [validate_unit] first, and
   these functions only of a unit that it does not validate.

   The README.md of middle_end/flambda2/rocq/ explains the terms
   refinement, run on its own and the validation. The proofs are in
   FlambdaValidateReadingProofs.v, which needs no review. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaSemanticsSpec
  FlambdaCompareSpec FlambdaNormaliseSpec FlambdaRecHandlersSpec
  FlambdaUnusedStaticsSpec
  FlambdaLoopifySpec FlambdaStubCallsSpec FlambdaNeverReturnsSpec
  FlambdaLiftSpec FlambdaGuardScopeSpec FlambdaArrayLoadSpec
  FlambdaValidateSpec FlambdaValidateKnowingSpec FlambdaImportsSpec
  FlambdaValidateImportsSpec.
From OxCamlFlambda2Types Require FlambdaSimplifyCarriedSpec.
Import ListNotations.

(* ======================================================================== *)
(* The fold of known arrays                                                 *)
(* ======================================================================== *)

(* The fold in a body and in the handler of each of its recursive
   continuations, nested ones included. Nothing is known at the start of a
   recursive handler. *)
Definition read_arrays_in_code (body : expr) : expr :=
  rewrite_rec_handlers load_known_arrays (load_known_arrays body).

(* The fold in a unit: in the term itself and in the body of each piece of
   code. *)
Definition read_arrays (e : expr) : expr :=
  rewrite_code read_arrays_in_code (read_arrays_in_code e).

(* [normalise_before] (FlambdaValidateSpec.v), with the rounds of its second
   phase given the continuations [avoid]: none of the names that they make
   is one of these. *)
Definition normalise_before_avoiding (avoid : list continuation)
    (rounds : nat) (kept : list code_id) (e : expr) : expr :=
  demote_and_tidy rounds
    (iterate rounds (normalise_before_round_avoiding avoid kept)
       (guard_scope FlambdaSimplifyCarriedSpec.simplify_by_types_carried
          (iterate rounds (normalise_before_round_avoiding avoid kept)
             (iterate rounds first_phase_round e)))).

(* One round: make the loops of the term as [validate_unit] does first,
   normalise it, avoiding [avoid] for the names that the normalisation
   makes, and fold. Where the fold changes nothing, up to bound names
   ([expr_eqb]), the round gives the term back as it was, not normalised.
   The three steps that make the loops copy those at the head of
   [validate_unit], and no statement ties the two together. *)
Definition reading_round (avoid : list continuation) (rounds : nat)
    (G : loopified) (kept : list code_id) (e : expr) : expr :=
  let normalised :=
    normalise_before_avoiding avoid rounds kept
      (loopify_unit G (cut_returns [] (demote_full_stub_calls e)))
  in
  let read := read_arrays normalised in
  if expr_eqb [] [] normalised read then e else read.

(* The term before as the validation here takes it: at most [rounds]
   rounds of [reading_round], with the early stop of [iterate]. *)
Definition normalise_reading (rounds : nat) (avoid : list continuation)
    (G : loopified) (kept : list code_id) (e : expr) : expr :=
  iterate rounds (reading_round avoid rounds G kept) e.

(* ======================================================================== *)
(* The check                                                                *)
(* ======================================================================== *)

(* The term before as the two functions below pass it on. As in
   [validate_unit_knowing], the rounds avoid the return and exception
   continuations of the unit of each lifting and those given for the loops. *)
Definition before_read (rounds : nat) (G : loopified) (Ls : list lifting)
    (kept : list code_id) (before : expr) : expr :=
  normalise_reading rounds (unit_continuations Ls ++ map snd G) G kept
    before.

Definition validate_unit_reading (rounds : nat) (unused : dropped)
    (slots : list value_slot) (G : loopified) (Ls : list lifting)
    (kept : list code_id) (before after : expr) : validation :=
  validate_unit rounds unused slots G Ls kept
    (before_read rounds G Ls kept before) after.

(* The same with [validate_unit_knowing]. *)
Definition validate_unit_knowing_reading (rounds : nat) (unused : dropped)
    (slots : list value_slot) (G : loopified) (Ls : list lifting)
    (kept : list code_id) (before after : expr) : validation :=
  validate_unit_knowing rounds unused slots G Ls kept
    (before_read rounds G Ls kept before) after.

(* ======================================================================== *)
(* The statements                                                           *)
(* ======================================================================== *)

(* The fold refines the term under all environments. *)
Definition read_arrays_refines_statement : Prop :=
  ∀ e : expr, expr_refines e (read_arrays e).

(* With no continuation to avoid, [normalise_before_avoiding] is
   [normalise_before]. *)
Definition normalise_before_avoiding_nothing_statement : Prop :=
  ∀ (rounds : nat) (kept : list code_id) (e : expr),
    normalise_before_avoiding [] rounds kept e
    = normalise_before rounds kept e.

Definition normalise_reading_refines_statement : Prop :=
  ∀ (rounds : nat) (avoid : list continuation) (G : loopified)
    (kept : list code_id) (e : expr),
    expr_refines e (normalise_reading rounds avoid G kept e).

(* If a round gives a term back unchanged, as it does where it folds
   nothing, [normalise_reading] gives that term. *)
Definition normalise_reading_nothing_read_statement : Prop :=
  ∀ (rounds : nat) (avoid : list continuation) (G : loopified)
    (kept : list code_id) (e : expr),
    reading_round avoid rounds G kept e = e ->
    normalise_reading rounds avoid G kept e = e.

(* Where [validate_unit_reading] gives a verdict other than [Not_validated],
   the term after refines the term before, each run on its own. *)
Definition validate_unit_reading_sound_statement : Prop :=
  ∀ (rounds : nat) (unused : dropped) (slots : list value_slot)
    (G : loopified) (Ls : list lifting) (kept : list code_id)
    (before after : expr),
    validate_unit_reading rounds unused slots G Ls kept before after
    <> Not_validated ->
    program_refines before after.

Definition validate_unit_knowing_reading_sound_statement : Prop :=
  ∀ (rounds : nat) (unused : dropped) (slots : list value_slot)
    (G : loopified) (Ls : list lifting) (kept : list code_id)
    (before after : expr),
    validate_unit_knowing_reading rounds unused slots G Ls kept before
      after
    <> Not_validated ->
    program_refines before after.

(* Where the test of FlambdaValidateImportsSpec.v accepts the verdict for
   [before_read] of the term before and the term after, at the imports, the
   term after refines the term before, each run from those imports. *)
Definition validate_unit_reading_verdict_imports_statement : Prop :=
  ∀ (imports : list (symbol * import_class)) (rounds : nat)
    (unused : dropped) (slots : list value_slot) (G : loopified)
    (Ls : list lifting) (kept : list code_id) (before after : expr),
    verdict_holds_from (imports_statics imports) rounds unused slots G Ls
      kept (before_read rounds G Ls kept before) after
      (validate_unit_reading rounds unused slots G Ls kept before after)
    = true ->
    unit_refines imports before after.

(* The same with [validate_unit_knowing_reading]. *)
Definition validate_unit_knowing_reading_verdict_imports_statement : Prop :=
  ∀ (imports : list (symbol * import_class)) (rounds : nat)
    (unused : dropped) (slots : list value_slot) (G : loopified)
    (Ls : list lifting) (kept : list code_id) (before after : expr),
    verdict_knowing_holds_from (imports_statics imports) rounds unused
      slots G Ls kept (before_read rounds G Ls kept before) after
      (validate_unit_knowing_reading rounds unused slots G Ls kept before
         after)
    = true ->
    unit_refines imports before after.
