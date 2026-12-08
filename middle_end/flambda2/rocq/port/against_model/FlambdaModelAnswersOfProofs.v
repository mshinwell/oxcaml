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


(* Proofs of the statements of FlambdaModelAnswersOfSpec.v. Nothing here
   needs review.

   The judgement and the refinement speak of the same runs: where the
   term exits, the rebuilt term ends; and where the rebuilt term ends,
   the term goes wrong or exits. Two facts of the model tie the parts: a
   state leaves at most one world ([exits_world_unique]), and a state
   that exits does not go wrong ([behaviour_unique]). A rebuilding after
   a refinement is proved with the two one-way premises on the answers;
   the form with one two-way premise, and the form at [answers_of R] for
   a reflexive and transitive [R], follow from it. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaValueSpec
  FlambdaHeapSpec FlambdaSemanticsSpec FlambdaExitWorldSpec
  FlambdaWellFormedSpec FlambdaRangeSpec FlambdaRunUnderSpec.
From OxCamlFlambda2 Require FlambdaExitWorldProofs
  FlambdaSemanticsLawsProofs.
From OxCamlFlambda2Types Require Import FlambdaTypingEnv.
From SimplifyAgainstModel Require Import FlambdaModelExitsSpec
  FlambdaModelAnswersOfSpec.
Import ListNotations.

(* ======================================================================== *)
(* Exits and behaviours                                                     *)
(* ======================================================================== *)

(* A state that leaves a world does not go wrong. *)
Lemma exits_not_wrong (s : state) (w : exit_world) :
  exits_world s w -> behaves s Goes_wrong -> False.
Proof.
  intros Hexit Hwrong.
  pose proof (FlambdaSemanticsLawsProofs.behaviour_unique s _ _
                (FlambdaExitWorldProofs.exits_world_exits s w Hexit) Hwrong)
    as Heq.
  discriminate Heq.
Qed.

(* A state that ends has a behaviour that is not divergence. *)
Lemma ends_behaves (s : state) (o : ending) :
  ends s o -> exists b : behaviour, b <> Diverges /\ behaves s b.
Proof.
  destruct o as [w | ]; cbn [ends]; intros Hends.
  - exists (Exits (exit_cont w) (exit_values w) (exit_heap w)).
    split; [ discriminate | ].
    exact (FlambdaExitWorldProofs.exits_world_exits s w Hends).
  - exists Goes_wrong. split; [ discriminate | exact Hends ].
Qed.

(* ======================================================================== *)
(* The judgement at the answers of a relation is the refinement             *)
(* ======================================================================== *)

Theorem refines_world_from_rebuilt : refines_world_from_rebuilt_statement.
Proof.
  intros good tenv R e e' Hrefines vars statics hp rd valuation Hstart
    Hclosed Hrange.
  destruct (Hrefines vars statics hp rd valuation Hstart Hclosed Hrange)
    as [Hexits Hends].
  split.
  - intros w Hw _ _. destruct (Hexits w Hw) as (w' & Hw' & _).
    exists (Leaves w'). exact Hw'.
  - intros o Ho. destruct (ends_behaves _ o Ho) as (b & Hb & Hbehaves).
    destruct (Hends b Hb Hbehaves) as [Hwrong | (w & Hw)];
      [ left; exact Hwrong | right ].
    destruct (Hexits w Hw) as (w' & Hw' & HR).
    exists w. split; [ exact Hw | ].
    destruct o as [w1 | ]; cbn [ends] in Ho.
    + exists w1. split; [ reflexivity | ].
      rewrite (FlambdaExitWorldProofs.exits_world_unique _ _ _ Ho Hw').
      exact HR.
    + exfalso. exact (exits_not_wrong _ _ Hw' Ho).
Qed.

Theorem rebuilt_refines_world_from : rebuilt_refines_world_from_statement.
Proof.
  intros good tenv R e e' Hrelated Hrebuilt vars statics hp rd valuation
    Hstart Hclosed Hrange.
  destruct (Hrebuilt vars statics hp rd valuation Hstart Hclosed Hrange)
    as [Hanswered Hallowed].
  split.
  - intros w Hw.
    destruct (Hrelated vars statics hp rd valuation w Hstart Hclosed Hrange
                Hw) as (w' & HR).
    destruct (Hanswered w Hw
                (ex_intro _ (Leaves w') (ex_intro _ w' (conj eq_refl HR))))
      as (o & Ho).
    { intros (w0 & Hfails & _). discriminate Hfails. }
    destruct (Hallowed o Ho) as [Hwrong | (w0 & Hw0 & (w1 & -> & HR1))].
    + exfalso. exact (exits_not_wrong _ _ Hw Hwrong).
    + rewrite <- (FlambdaExitWorldProofs.exits_world_unique _ _ _ Hw Hw0)
        in HR1.
      exists w1. split; [ exact Ho | exact HR1 ].
  - intros b Hb Hbehaves. destruct b as [k vs h | | ].
    + destruct (proj1 (FlambdaExitWorldProofs.exits_world_behaves _ k vs h)
                  Hbehaves) as (st & rd' & Hw').
      destruct (Hallowed (Leaves (Exit_world k vs st h rd')) Hw')
        as [Hwrong | (w & Hw & _)];
        [ left; exact Hwrong | right; exists w; exact Hw ].
    + destruct (Hallowed Fails Hbehaves) as [Hwrong | (w & Hw & _)];
        [ left; exact Hwrong | right; exists w; exact Hw ].
    + contradiction.
Qed.

Theorem rebuilt_answers_of_iff : rebuilt_answers_of_iff_statement.
Proof.
  intros good tenv R e e' Htotal. split.
  - apply rebuilt_refines_world_from.
    intros vars statics hp rd valuation w _ _ _ _. exact (Htotal w).
  - apply refines_world_from_rebuilt.
Qed.

(* ======================================================================== *)
(* A refinement, then a rebuilding                                          *)
(* ======================================================================== *)

Theorem rebuilt_under_after_refinement : rebuilt_under_after_refinement_statement.
Proof.
  intros good tenv after R e e1 e' Hrefines Hback Hforth Hrebuilt vars
    statics hp rd valuation Hstart Hclosed Hrange.
  destruct (Hrefines vars statics hp rd valuation Hstart Hclosed Hrange)
    as [[Hexits Hends] Hrange1].
  destruct (Hrebuilt vars statics hp rd valuation Hstart Hclosed Hrange1)
    as [Hanswered Hallowed].
  split.
  - intros w Hw Hsome Hnot_fails. destruct (Hexits w Hw) as (w1 & Hw1 & HR).
    apply (Hanswered w1 Hw1).
    + exact (Hforth vars w w1 HR Hsome).
    + intros Hfails1. exact (Hnot_fails (Hback vars w w1 Fails HR Hfails1)).
  - intros o Ho. destruct (Hallowed o Ho) as [Hwrong1 | (w1 & Hw1 & Hafter1)].
    + destruct (Hends Goes_wrong ltac:(discriminate) Hwrong1)
        as [Hwrong | (w & Hw)]; [ left; exact Hwrong | ].
      exfalso. destruct (Hexits w Hw) as (w1' & Hw1' & _).
      exact (exits_not_wrong _ _ Hw1' Hwrong1).
    + destruct (Hends (Exits (exit_cont w1) (exit_values w1) (exit_heap w1))
                  ltac:(discriminate)
                  (FlambdaExitWorldProofs.exits_world_exits _ _ Hw1))
        as [Hwrong | (w & Hw)]; [ left; exact Hwrong | right ].
      exists w. split; [ exact Hw | ].
      destruct (Hexits w Hw) as (w1' & Hw1' & HR).
      rewrite (FlambdaExitWorldProofs.exits_world_unique _ _ _ Hw1' Hw1)
        in HR.
      exact (Hback vars w w1 o HR Hafter1).
Qed.

Theorem rebuilt_under_after_refinement_alike : rebuilt_under_after_refinement_alike_statement.
Proof.
  intros good tenv after R e e1 e' Hrefines Halike.
  apply (rebuilt_under_after_refinement good tenv after R e e1 e' Hrefines).
  - intros vars w w1 o HR Hafter1.
    exact (proj2 (Halike vars w w1 o HR) Hafter1).
  - intros vars w w1 HR (o & Hafter). exists o.
    exact (proj1 (Halike vars w w1 o HR) Hafter).
Qed.

Theorem rebuilt_answers_of_after_refinement : rebuilt_answers_of_after_refinement_statement.
Proof.
  intros good tenv R e e1 e' Hrefl Htrans Hrefines.
  apply (rebuilt_under_after_refinement good tenv (answers_of R) R e e1 e'
           Hrefines).
  - intros vars w w1 o HR (w' & -> & HR1). exists w'.
    split; [ reflexivity | exact (Htrans w w1 w' HR HR1) ].
  - intros vars w w1 _ _. exists (Leaves w1), w1.
    split; [ reflexivity | exact (Hrefl w1) ].
Qed.

(* ======================================================================== *)
(* Two answers at the top of a unit                                         *)
(* ======================================================================== *)

Theorem answers_of_same_exit_stable : answers_of_same_exit_stable_statement.
Proof.
  intros vars w w1 o (Hcont & Hvalues & Hheap). split;
    intros (w' & -> & (Hcont' & Hvalues' & Hheap')); exists w';
    (split; [ reflexivity | ]); unfold same_exit; repeat split; congruence.
Qed.

Theorem answers_same_not_stable : answers_same_not_stable_statement.
Proof.
  intros Hstable.
  pose proof (proj1 (Hstable []
                       (Exit_world 1%positive [] empty_static_env empty_heap
                          no_reads)
                       (Exit_world 1%positive []
                          (Static_env [] [(3%positive, Static_block 0%Z [])])
                          empty_heap no_reads)
                       (Leaves (Exit_world 1%positive [] empty_static_env
                                  empty_heap no_reads))
                       (conj eq_refl (conj eq_refl eq_refl)))
                eq_refl) as Heq.
  discriminate Heq.
Qed.
