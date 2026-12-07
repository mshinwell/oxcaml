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


(* Laws under renaming of the validation that first folds known arrays.

   This file is to be reviewed: the statements. It has no definition.

   [validate_unit_reading] and [validate_unit_knowing_reading]
   (FlambdaValidateReadingSpec.v) ask [validate_unit] and
   [validate_unit_knowing] of the term after and of the term before after
   rounds of [reading_round]. A round makes the loops of the term and
   normalises it ([normalise_before_avoiding]); then [read_arrays] folds
   the lengths of known arrays to constants, and loads at constant indices
   from them to the elements. If the fold changes nothing up to bound
   names, the round returns its input, and otherwise the folded term.

   The statements, in the forms of FlambdaValidatorEquivarianceSpec.v, say:
   - [read_arrays] keeps scope and commutes with renaming;
   - [normalise_before_avoiding], [reading_round], [normalise_reading] and
     [before_read] keep scope. They commute with renaming up to the names
     they make; for [normalise_reading] this law requires every loop
     continuation to be among those to avoid;
   - the two checks, and the tests of their verdicts from a static
     environment, answer the same of a pair of terms and of the pair
     renamed.
   The loops, and the liftings with the continuations of their units, are
   renamed with the terms. Every statement but
   [read_arrays_equivariant_statement] assumes that the code of the term
   before is closed. The README.md of middle_end/flambda2/rocq/ explains
   the terms renaming and keeps scope. The proofs, in
   FlambdaValidateReadingRenameProofs.v, need no review. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaContainerTypesSpec
  FlambdaSemanticsSpec FlambdaNominalSpec FlambdaBindersSpec
  FlambdaUnusedStaticsSpec FlambdaLoopifySpec FlambdaLiftSpec
  FlambdaValidateSpec FlambdaValidatorEquivarianceSpec
  FlambdaValidateKnowingSpec FlambdaValidateImportsSpec
  FlambdaValidateReadingSpec.
Import ListNotations.

(* ======================================================================== *)
(* The fold of known arrays                                                 *)
(* ======================================================================== *)

Definition read_arrays_equivariant_statement : Prop :=
  rewrite_equivariant read_arrays.

Definition read_arrays_keeps_scope_statement : Prop :=
  keeps_scope read_arrays.

(* ======================================================================== *)
(* The normalisation of a round                                             *)
(* ======================================================================== *)

Definition normalise_before_avoiding_keeps_scope_statement : Prop :=
  ∀ (avoid : list continuation) (rounds : nat) (kept : list code_id),
    keeps_scope (normalise_before_avoiding avoid rounds kept).

Definition normalise_before_avoiding_equivariant_up_to_statement : Prop :=
  ∀ (rounds : nat) (kept : list code_id),
    equivariant_up_to_avoiding
      (fun avoid => normalise_before_avoiding avoid rounds kept).

(* ======================================================================== *)
(* A round, and the rounds                                                  *)
(* ======================================================================== *)

Definition reading_round_keeps_scope_statement : Prop :=
  ∀ (avoid : list continuation) (rounds : nat) (G : loopified)
    (kept : list code_id),
    keeps_scope (reading_round avoid rounds G kept).

(* With the term, the continuations to avoid and the loops renamed, the
   round gives its result for the term under a second renaming. That one
   renames the free names of the result and the continuations to avoid as
   the first renaming does. *)
Definition reading_round_renamed_statement : Prop :=
  ∀ (r : renaming) (avoid : list continuation) (rounds : nat)
    (G : loopified) (kept : list code_id) (e : expr),
    code_closed e = true ->
    ∃ r' : renaming,
      renames_alike r r' (reading_round avoid rounds G kept e)
      ∧ rename_conts_alike r r' avoid
      ∧ reading_round (map (rename_continuation r) avoid) rounds
          (rename_loopified r G) kept (rename_expr r e)
        = rename_expr r' (reading_round avoid rounds G kept e).

Definition normalise_reading_keeps_scope_statement : Prop :=
  ∀ (rounds : nat) (avoid : list continuation) (G : loopified)
    (kept : list code_id),
    keeps_scope (normalise_reading rounds avoid G kept).

(* [normalise_reading] has the same law, where the continuations of the
   loops are among those to avoid. *)
Definition normalise_reading_renamed_statement : Prop :=
  ∀ (r : renaming) (rounds : nat) (avoid : list continuation)
    (G : loopified) (kept : list code_id) (e : expr),
    code_closed e = true ->
    (∀ k : continuation,
       among k (map snd G) = true -> among k avoid = true) ->
    ∃ r' : renaming,
      renames_alike r r' (normalise_reading rounds avoid G kept e)
      ∧ rename_conts_alike r r' avoid
      ∧ normalise_reading rounds (map (rename_continuation r) avoid)
          (rename_loopified r G) kept (rename_expr r e)
        = rename_expr r' (normalise_reading rounds avoid G kept e).

(* ======================================================================== *)
(* The term that the checks give                                            *)
(* ======================================================================== *)

Definition before_read_keeps_scope_statement : Prop :=
  ∀ (rounds : nat) (G : loopified) (Ls : list lifting)
    (kept : list code_id),
    keeps_scope (before_read rounds G Ls kept).

(* [before_read] has the same law, with the liftings renamed too, and the
   second renaming renames [unit_continuations] of the liftings and the
   continuations of the loops as the first does. *)
Definition before_read_renamed_statement : Prop :=
  ∀ (r : renaming) (rounds : nat) (G : loopified) (Ls : list lifting)
    (kept : list code_id) (before : expr),
    code_closed before = true ->
    ∃ r' : renaming,
      renames_alike r r' (before_read rounds G Ls kept before)
      ∧ rename_conts_alike r r' (unit_continuations Ls ++ map snd G)
      ∧ before_read rounds (rename_loopified r G)
          (map (rename_lifting r) Ls) kept (rename_expr r before)
        = rename_expr r' (before_read rounds G Ls kept before).

(* ======================================================================== *)
(* The checks                                                               *)
(* ======================================================================== *)

(* [validate_unit_reading] and [validate_unit_knowing_reading] each answer
   the same of a pair of terms and of the pair renamed, with the loops and
   the liftings renamed too. *)
Definition validate_unit_reading_equivariant_statement : Prop :=
  ∀ (r : renaming) (rounds : nat) (unused : dropped)
    (slots : list value_slot) (G : loopified) (Ls : list lifting)
    (kept : list code_id) (before after : expr),
    code_closed before = true ->
    validate_unit_reading rounds unused slots (rename_loopified r G)
      (map (rename_lifting r) Ls) kept (rename_expr r before)
      (rename_expr r after)
    = validate_unit_reading rounds unused slots G Ls kept before after.

Definition validate_unit_knowing_reading_equivariant_statement : Prop :=
  ∀ (r : renaming) (rounds : nat) (unused : dropped)
    (slots : list value_slot) (G : loopified) (Ls : list lifting)
    (kept : list code_id) (before after : expr),
    code_closed before = true ->
    validate_unit_knowing_reading rounds unused slots
      (rename_loopified r G) (map (rename_lifting r) Ls) kept
      (rename_expr r before) (rename_expr r after)
    = validate_unit_knowing_reading rounds unused slots G Ls kept before
        after.

(* ======================================================================== *)
(* The verdict that the checks give                                         *)
(* ======================================================================== *)

(* [verdict_holds_from], of the verdict of [validate_unit_reading] and the
   term that [before_read] gives, answers the same of a pair of terms and of
   the pair renamed, under the same static environment. *)
Definition validate_unit_reading_holds_from_equivariant_statement : Prop :=
  ∀ (r : renaming) (statics : static_env) (rounds : nat) (unused : dropped)
    (slots : list value_slot) (G : loopified) (Ls : list lifting)
    (kept : list code_id) (before after : expr),
    code_closed before = true ->
    verdict_holds_from statics rounds unused slots (rename_loopified r G)
      (map (rename_lifting r) Ls) kept
      (before_read rounds (rename_loopified r G)
         (map (rename_lifting r) Ls) kept (rename_expr r before))
      (rename_expr r after)
      (validate_unit_reading rounds unused slots (rename_loopified r G)
         (map (rename_lifting r) Ls) kept (rename_expr r before)
         (rename_expr r after))
    = verdict_holds_from statics rounds unused slots G Ls kept
        (before_read rounds G Ls kept before) after
        (validate_unit_reading rounds unused slots G Ls kept before after).

(* [verdict_knowing_holds_from] has the same law, of the verdict of
   [validate_unit_knowing_reading]. *)
Definition validate_unit_knowing_reading_holds_from_equivariant_statement : Prop
  :=
  ∀ (r : renaming) (statics : static_env) (rounds : nat) (unused : dropped)
    (slots : list value_slot) (G : loopified) (Ls : list lifting)
    (kept : list code_id) (before after : expr),
    code_closed before = true ->
    verdict_knowing_holds_from statics rounds unused slots
      (rename_loopified r G) (map (rename_lifting r) Ls) kept
      (before_read rounds (rename_loopified r G)
         (map (rename_lifting r) Ls) kept (rename_expr r before))
      (rename_expr r after)
      (validate_unit_knowing_reading rounds unused slots
         (rename_loopified r G) (map (rename_lifting r) Ls) kept
         (rename_expr r before) (rename_expr r after))
    = verdict_knowing_holds_from statics rounds unused slots G Ls kept
        (before_read rounds G Ls kept before) after
        (validate_unit_knowing_reading rounds unused slots G Ls kept
           before after).
