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

(* Proofs of the statements of FlambdaValidateWrappersObservedSpec.v.
   Nothing here needs review.

   Each check asks [validate_unit] or [validate_unit_knowing] of terms
   made from the two units, and FlambdaValidateObservedProofs.v relates
   those terms under observers. The term made from the unit before
   refines it under all environments, and the unit after refines the
   term made from it under all environments: so the two units given
   are related too. The passage to the worlds is made once, for the
   units given. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaValueSpec
  FlambdaSemanticsSpec FlambdaHeapSpec FlambdaBindersSpec FlambdaImportsSpec
  FlambdaExitWorldSpec FlambdaObserversSpec FlambdaObserversProofs
  FlambdaUnusedStaticsSpec FlambdaLoopifySpec FlambdaLiftSpec
  FlambdaValidateSpec FlambdaValidateKnowingSpec FlambdaValidateImportsSpec
  FlambdaValidateReadingSpec FlambdaValidateReadingProofs
  FlambdaValidateDemotedSpec FlambdaValidateDemotedProofs
  FlambdaValidateInliningSpec FlambdaValidateInliningProofs
  FlambdaValidateObservedSpec FlambdaValidateObservedProofs
  FlambdaValidateWrappersObservedSpec.
Import ListNotations.

(* ======================================================================== *)
(* The two ends                                                             *)
(* ======================================================================== *)

(* A term that refines under all environments a term related under
   observers to a third is related to the third. *)
Lemma under_observers_from_refined (slots : list value_slot)
    (statics : static_env) (hp : heap) (rd : read_record)
    (before made after : expr) :
  expr_refines before made ->
  refines_under_observers slots statics hp rd made after ->
  refines_under_observers slots statics hp rd before after.
Proof.
  intros Hmade Hrelated.
  exact (refines_under_observers_trans _ _ _ _ _ _ _
           (expr_refines_under_observers _ _ _ _ _ _ Hmade) Hrelated).
Qed.

(* A term related under observers to a second, which refines a third
   under all environments, is related to the third. *)
Lemma under_observers_to_refining (slots : list value_slot)
    (statics : static_env) (hp : heap) (rd : read_record)
    (before made after : expr) :
  expr_refines made after ->
  refines_under_observers slots statics hp rd before made ->
  refines_under_observers slots statics hp rd before after.
Proof.
  intros Hmade Hrelated.
  exact (refines_under_observers_trans _ _ _ _ _ _ _ Hrelated
           (expr_refines_under_observers _ _ _ _ _ _ Hmade)).
Qed.

(* ======================================================================== *)
(* The checks that read the known arrays                                    *)
(* ======================================================================== *)

Theorem validate_unit_reading_under_observers :
  validate_unit_reading_under_observers_statement.
Proof.
  intros imports rounds unused slots G Ls kept before after Hholds.
  apply (under_observers_from_refined _ _ _ _ _ _ _
           (before_read_refines rounds G Ls kept before)).
  exact (validate_unit_under_observers imports rounds unused slots G Ls
           kept _ _ Hholds).
Qed.

Theorem validate_unit_reading_observed :
  validate_unit_reading_observed_statement.
Proof.
  intros imports rounds unused slots G Ls kept before after Hholds Hbefore
    Hafter.
  apply (under_observers_observed imports slots before after Hbefore Hafter).
  exact (validate_unit_reading_under_observers imports rounds unused slots G
           Ls kept before after Hholds).
Qed.

Theorem validate_unit_reading_observed_alone :
  validate_unit_reading_observed_alone_statement.
Proof.
  intros rounds unused slots G Ls kept before after Hvalidated Hbefore
    Hafter.
  exact (validate_unit_reading_observed [] rounds unused slots G Ls kept
           before after
           (verdict_holds_from_nothing rounds unused slots G Ls kept _ _ _
              Hvalidated)
           Hbefore Hafter).
Qed.

Theorem validate_unit_knowing_reading_under_observers :
  validate_unit_knowing_reading_under_observers_statement.
Proof.
  intros imports rounds unused slots G Ls kept before after Hholds.
  apply (under_observers_from_refined _ _ _ _ _ _ _
           (before_read_refines rounds G Ls kept before)).
  exact (validate_unit_knowing_under_observers imports rounds unused slots G Ls
           kept _ _ Hholds).
Qed.

Theorem validate_unit_knowing_reading_observed :
  validate_unit_knowing_reading_observed_statement.
Proof.
  intros imports rounds unused slots G Ls kept before after Hholds Hbefore
    Hafter.
  apply (under_observers_observed imports slots before after Hbefore Hafter).
  exact (validate_unit_knowing_reading_under_observers imports rounds unused
           slots G Ls kept before after Hholds).
Qed.

Theorem validate_unit_knowing_reading_observed_alone :
  validate_unit_knowing_reading_observed_alone_statement.
Proof.
  intros rounds unused slots G Ls kept before after Hvalidated Hbefore
    Hafter.
  exact (validate_unit_knowing_reading_observed [] rounds unused slots G Ls kept
           before after
           (verdict_holds_from_nothing rounds unused slots G Ls kept _ _ _
              Hvalidated)
           Hbefore Hafter).
Qed.

(* ======================================================================== *)
(* The checks that demote the handlers of the unit after                    *)
(* ======================================================================== *)

Theorem validate_unit_demoted_under_observers :
  validate_unit_demoted_under_observers_statement.
Proof.
  intros imports rounds unused slots G Ls kept before after Hholds.
  apply (under_observers_to_refining _ _ _ _ _ _ _
           (after_demoted_refines after)).
  exact (validate_unit_under_observers imports rounds unused slots G Ls
           kept _ _ Hholds).
Qed.

Theorem validate_unit_demoted_observed :
  validate_unit_demoted_observed_statement.
Proof.
  intros imports rounds unused slots G Ls kept before after Hholds Hbefore
    Hafter.
  apply (under_observers_observed imports slots before after Hbefore Hafter).
  exact (validate_unit_demoted_under_observers imports rounds unused slots G
           Ls kept before after Hholds).
Qed.

Theorem validate_unit_demoted_observed_alone :
  validate_unit_demoted_observed_alone_statement.
Proof.
  intros rounds unused slots G Ls kept before after Hvalidated Hbefore
    Hafter.
  exact (validate_unit_demoted_observed [] rounds unused slots G Ls kept
           before after
           (verdict_holds_from_nothing rounds unused slots G Ls kept _ _ _
              Hvalidated)
           Hbefore Hafter).
Qed.

Theorem validate_unit_knowing_demoted_under_observers :
  validate_unit_knowing_demoted_under_observers_statement.
Proof.
  intros imports rounds unused slots G Ls kept before after Hholds.
  apply (under_observers_to_refining _ _ _ _ _ _ _
           (after_demoted_refines after)).
  exact (validate_unit_knowing_under_observers imports rounds unused slots G Ls
           kept _ _ Hholds).
Qed.

Theorem validate_unit_knowing_demoted_observed :
  validate_unit_knowing_demoted_observed_statement.
Proof.
  intros imports rounds unused slots G Ls kept before after Hholds Hbefore
    Hafter.
  apply (under_observers_observed imports slots before after Hbefore Hafter).
  exact (validate_unit_knowing_demoted_under_observers imports rounds unused
           slots G Ls kept before after Hholds).
Qed.

Theorem validate_unit_knowing_demoted_observed_alone :
  validate_unit_knowing_demoted_observed_alone_statement.
Proof.
  intros rounds unused slots G Ls kept before after Hvalidated Hbefore
    Hafter.
  exact (validate_unit_knowing_demoted_observed [] rounds unused slots G Ls kept
           before after
           (verdict_holds_from_nothing rounds unused slots G Ls kept _ _ _
              Hvalidated)
           Hbefore Hafter).
Qed.

Theorem validate_unit_reading_demoted_under_observers :
  validate_unit_reading_demoted_under_observers_statement.
Proof.
  intros imports rounds unused slots G Ls kept before after Hholds.
  apply (under_observers_from_refined _ _ _ _ _ _ _
           (before_read_refines rounds G Ls kept before)).
  apply (under_observers_to_refining _ _ _ _ _ _ _
           (after_demoted_refines after)).
  exact (validate_unit_under_observers imports rounds unused slots G Ls
           kept _ _ Hholds).
Qed.

Theorem validate_unit_reading_demoted_observed :
  validate_unit_reading_demoted_observed_statement.
Proof.
  intros imports rounds unused slots G Ls kept before after Hholds Hbefore
    Hafter.
  apply (under_observers_observed imports slots before after Hbefore Hafter).
  exact (validate_unit_reading_demoted_under_observers imports rounds unused
           slots G Ls kept before after Hholds).
Qed.

Theorem validate_unit_reading_demoted_observed_alone :
  validate_unit_reading_demoted_observed_alone_statement.
Proof.
  intros rounds unused slots G Ls kept before after Hvalidated Hbefore
    Hafter.
  exact (validate_unit_reading_demoted_observed [] rounds unused slots G Ls kept
           before after
           (verdict_holds_from_nothing rounds unused slots G Ls kept _ _ _
              Hvalidated)
           Hbefore Hafter).
Qed.

Theorem validate_knowing_reading_demoted_under_observers :
  validate_knowing_reading_demoted_under_observers_statement.
Proof.
  intros imports rounds unused slots G Ls kept before after Hholds.
  apply (under_observers_from_refined _ _ _ _ _ _ _
           (before_read_refines rounds G Ls kept before)).
  apply (under_observers_to_refining _ _ _ _ _ _ _
           (after_demoted_refines after)).
  exact (validate_unit_knowing_under_observers imports rounds unused slots G Ls
           kept _ _ Hholds).
Qed.

Theorem validate_unit_knowing_reading_demoted_observed :
  validate_unit_knowing_reading_demoted_observed_statement.
Proof.
  intros imports rounds unused slots G Ls kept before after Hholds Hbefore
    Hafter.
  apply (under_observers_observed imports slots before after Hbefore Hafter).
  exact (validate_knowing_reading_demoted_under_observers imports rounds unused
           slots G Ls kept before after Hholds).
Qed.

Theorem validate_unit_knowing_reading_demoted_observed_alone :
  validate_unit_knowing_reading_demoted_observed_alone_statement.
Proof.
  intros rounds unused slots G Ls kept before after Hvalidated Hbefore
    Hafter.
  exact (validate_unit_knowing_reading_demoted_observed [] rounds unused slots G
           Ls kept before after
           (verdict_holds_from_nothing rounds unused slots G Ls kept _ _ _
              Hvalidated)
           Hbefore Hafter).
Qed.

(* ======================================================================== *)
(* The checks that inline chosen calls                                      *)
(* ======================================================================== *)

Theorem validate_unit_inlining_under_observers :
  validate_unit_inlining_under_observers_statement.
Proof.
  intros imports choices rounds unused slots G Ls kept before after Hholds.
  apply (under_observers_from_refined _ _ _ _ _ _ _
           (before_inlined_refines choices G Ls before)).
  exact (validate_unit_under_observers imports rounds unused slots G Ls
           kept _ _ Hholds).
Qed.

Theorem validate_unit_inlining_observed :
  validate_unit_inlining_observed_statement.
Proof.
  intros imports choices rounds unused slots G Ls kept before after Hholds
    Hbefore Hafter.
  apply (under_observers_observed imports slots before after Hbefore Hafter).
  exact (validate_unit_inlining_under_observers imports choices rounds unused
           slots G Ls kept before after Hholds).
Qed.

Theorem validate_unit_inlining_observed_alone :
  validate_unit_inlining_observed_alone_statement.
Proof.
  intros choices rounds unused slots G Ls kept before after Hvalidated Hbefore
    Hafter.
  exact (validate_unit_inlining_observed [] choices rounds unused slots G Ls
           kept before after
           (verdict_holds_from_nothing rounds unused slots G Ls kept _ _ _
              Hvalidated)
           Hbefore Hafter).
Qed.

Theorem validate_unit_knowing_inlining_under_observers :
  validate_unit_knowing_inlining_under_observers_statement.
Proof.
  intros imports choices rounds unused slots G Ls kept before after Hholds.
  apply (under_observers_from_refined _ _ _ _ _ _ _
           (before_inlined_refines choices G Ls before)).
  exact (validate_unit_knowing_under_observers imports rounds unused slots G Ls
           kept _ _ Hholds).
Qed.

Theorem validate_unit_knowing_inlining_observed :
  validate_unit_knowing_inlining_observed_statement.
Proof.
  intros imports choices rounds unused slots G Ls kept before after Hholds
    Hbefore Hafter.
  apply (under_observers_observed imports slots before after Hbefore Hafter).
  exact (validate_unit_knowing_inlining_under_observers imports choices rounds
           unused slots G Ls kept before after Hholds).
Qed.

Theorem validate_unit_knowing_inlining_observed_alone :
  validate_unit_knowing_inlining_observed_alone_statement.
Proof.
  intros choices rounds unused slots G Ls kept before after Hvalidated Hbefore
    Hafter.
  exact (validate_unit_knowing_inlining_observed [] choices rounds unused slots
           G Ls kept before after
           (verdict_holds_from_nothing rounds unused slots G Ls kept _ _ _
              Hvalidated)
           Hbefore Hafter).
Qed.
