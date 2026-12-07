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


(* Proofs of the statements of FlambdaValidateCopyingObservedSpec.v.
   Nothing here needs review.

   The term that the check makes of the unit before is followed step by
   step: the rewrites that refine under all environments, each lifting
   and its rounds where the tests of the imports pass, and the copies,
   composed by [refines_under_observers_trans]. The two checks then
   follow from the statements of FlambdaValidateObservedSpec.v of the
   term made. With nothing imported every test of the imports passes. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaValueSpec
  FlambdaSemanticsSpec FlambdaHeapSpec FlambdaBindersSpec
  FlambdaNormaliseSpec FlambdaNormaliseProofs FlambdaUnusedStaticsSpec
  FlambdaLoopifySpec FlambdaLoopifyProofs FlambdaLiftSpec
  FlambdaCopyLetsSpec FlambdaValidateSpec FlambdaValidateKnowingSpec
  FlambdaImportsSpec FlambdaValidateImportsSpec FlambdaStubCallsSpec
  FlambdaStubCallsProofs FlambdaNeverReturnsSpec FlambdaNeverReturnsProofs
  FlambdaExitWorldSpec FlambdaObserversSpec FlambdaObserversProofs
  FlambdaUnitFromProofs FlambdaValidateRelatedSpec
  FlambdaValidateRelatedProofs FlambdaValidateCopyingSpec
  FlambdaLiftTestedObservedSpec FlambdaLiftTestedObservedProofs
  FlambdaCopyLetsObservedSpec FlambdaCopyLetsObservedProofs
  FlambdaValidateObservedSpec FlambdaValidateObservedProofs
  FlambdaValidateCopyingObservedSpec.
Import ListNotations.

(* ======================================================================== *)
(* With nothing imported                                                    *)
(* ======================================================================== *)

Lemma normalise_lifted_own_free_in_nothing (calling own : bool)
    (rounds : nat) (avoid : list continuation) (kept : list code_id)
    (e : expr) :
  normalise_lifted_own_free_in (imports_statics []) calling own rounds avoid
    kept e
  = true.
Proof.
  unfold normalise_lifted_own_free_in. cbv zeta.
  rewrite !known_own_free_in_nothing. reflexivity.
Qed.

Lemma lifted_steps_free_in_nothing (rounds : nat) (avoid : list continuation)
    (Ls : list lifting) (kept : list code_id) :
  ∀ e : expr,
    lifted_steps_free_in (imports_statics []) rounds avoid Ls kept e = true.
Proof.
  induction Ls as [ | L Ls IH]; intros e; cbn [lifted_steps_free_in];
    [ reflexivity | ].
  rewrite lifting_free_in_nothing, normalise_lifted_own_free_in_nothing, IH.
  reflexivity.
Qed.

Lemma before_copied_holds_from_nothing (rounds : nat) (G : loopified)
    (Ls : list lifting) (L : lifting) (Ls' : list lifting)
    (kept : list code_id) (before : expr) :
  before_copied_holds_from (imports_statics []) rounds G Ls L Ls' kept before
  = true.
Proof.
  unfold before_copied_holds_from. cbv zeta.
  rewrite lifted_steps_free_in_nothing, lifting_free_in_nothing.
  reflexivity.
Qed.

(* ======================================================================== *)
(* The relation at the empty list of value slots                            *)
(* ======================================================================== *)

(* An observer of [slots] is an observer of the empty list: the relation
   at the empty list gives it at every [slots]. *)
Lemma under_observers_any_slots (slots : list value_slot)
    (statics : static_env) (hp : heap) (rd : read_record) (e e' : expr) :
  refines_under_observers [] statics hp rd e e' ->
  refines_under_observers slots statics hp rd e e'.
Proof.
  intros Hrefines conts Hfollowed.
  exact (Hrefines conts (observers_any_slots slots conts Hfollowed)).
Qed.

(* ======================================================================== *)
(* The term that the check makes of the unit before                         *)
(* ======================================================================== *)

Theorem lifted_steps_refines_under_observers :
  lifted_steps_refines_under_observers_statement.
Proof.
  intros imports rounds avoid Ls kept.
  induction Ls as [ | L Ls IH]; intros e;
    cbn [lifted_steps_free_in lifted_steps].
  - intros _ conts _. apply observed_refines_refl.
  - intros Hfree.
    apply andb_true_iff in Hfree as [Hfree Hrest].
    apply andb_true_iff in Hfree as [Hlifting Hknown].
    apply (refines_under_observers_trans _ _ _ _ _ (with_lifting L e)).
    { exact (with_lifting_refines_under_observers imports L e Hlifting). }
    apply (refines_under_observers_trans _ _ _ _ _
      (normalise_lifted_own (made_closures_called L) (own_closures_known L)
         rounds avoid kept (with_lifting L e))).
    { (* the rounds, followed by observers *)
      intros conts Hfollowed. apply refines_observed.
      exact (normalise_lifted_own_refines_followed imports [] conts Hfollowed
               (made_closures_called L) (own_closures_known L) rounds avoid
               kept _ Hknown). }
    exact (IH _ Hrest).
Qed.

Theorem before_copied_refines_under_observers :
  before_copied_refines_under_observers_statement.
Proof.
  intros imports rounds G Ls L copies Ls' kept before Hholds.
  unfold before_copied_holds_from in Hholds. cbv zeta in Hholds.
  apply andb_true_iff in Hholds as [Hsteps Hlast].
  unfold before_copied.
  (* the stub calls demoted, the returns cut and the loops made *)
  apply (refines_under_observers_trans _ _ _ _ _
    (loopify_unit G (cut_returns [] (demote_full_stub_calls before)))).
  { apply expr_refines_under_observers.
    exact (expr_refines_trans _ _ _ (demote_full_stub_calls_refines before)
             (expr_refines_trans _ _ _ (cut_returns_refines _)
                (loopify_unit_refines G _))). }
  apply (refines_under_observers_trans _ _ _ _ _
    (lifted_steps rounds (copied_avoiding G Ls L Ls') Ls kept
       (loopify_unit G (cut_returns [] (demote_full_stub_calls before))))).
  { exact (lifted_steps_refines_under_observers imports rounds _ Ls kept _
             Hsteps). }
  apply (refines_under_observers_trans _ _ _ _ _ _ _
    (with_lifting_refines_under_observers imports L _ Hlast)).
  exact (with_let_copies_refines_under_observers imports [] copies _).
Qed.

(* ======================================================================== *)
(* The two checks                                                           *)
(* ======================================================================== *)

Theorem validate_unit_copying_under_observers :
  validate_unit_copying_under_observers_statement.
Proof.
  intros imports rounds unused slots G Ls L copies Ls' kept before after
    Hcopied Hverdict.
  apply (refines_under_observers_trans _ _ _ _ _
    (before_copied rounds G Ls L copies Ls' kept before)).
  { apply under_observers_any_slots.
    exact (before_copied_refines_under_observers imports rounds G Ls L copies
             Ls' kept before Hcopied). }
  exact (validate_unit_under_observers imports rounds unused slots G Ls' kept
           _ after Hverdict).
Qed.

Theorem validate_unit_copying_observed :
  validate_unit_copying_observed_statement.
Proof.
  intros imports rounds unused slots G Ls L copies Ls' kept before after
    Hcopied Hverdict Hbefore Hafter.
  apply (under_observers_observed imports slots before after Hbefore Hafter).
  exact (validate_unit_copying_under_observers imports rounds unused slots G
           Ls L copies Ls' kept before after Hcopied Hverdict).
Qed.

Theorem validate_unit_copying_observed_alone :
  validate_unit_copying_observed_alone_statement.
Proof.
  intros rounds unused slots G Ls L copies Ls' kept before after Hvalidated
    Hbefore Hafter.
  exact (validate_unit_copying_observed [] rounds unused slots G Ls L copies
           Ls' kept before after
           (before_copied_holds_from_nothing rounds G Ls L Ls' kept before)
           (verdict_holds_from_nothing rounds unused slots G Ls' kept _ after
              _ Hvalidated)
           Hbefore Hafter).
Qed.

Theorem validate_unit_knowing_copying_under_observers :
  validate_unit_knowing_copying_under_observers_statement.
Proof.
  intros imports rounds unused slots G Ls L copies Ls' kept before after
    Hcopied Hverdict.
  apply (refines_under_observers_trans _ _ _ _ _
    (before_copied rounds G Ls L copies Ls' kept before)).
  { apply under_observers_any_slots.
    exact (before_copied_refines_under_observers imports rounds G Ls L copies
             Ls' kept before Hcopied). }
  exact (validate_unit_knowing_under_observers imports rounds unused slots G
           Ls' kept _ after Hverdict).
Qed.

Theorem validate_unit_knowing_copying_observed :
  validate_unit_knowing_copying_observed_statement.
Proof.
  intros imports rounds unused slots G Ls L copies Ls' kept before after
    Hcopied Hverdict Hbefore Hafter.
  apply (under_observers_observed imports slots before after Hbefore Hafter).
  exact (validate_unit_knowing_copying_under_observers imports rounds unused
           slots G Ls L copies Ls' kept before after Hcopied Hverdict).
Qed.

Theorem validate_unit_knowing_copying_observed_alone :
  validate_unit_knowing_copying_observed_alone_statement.
Proof.
  intros rounds unused slots G Ls L copies Ls' kept before after Hvalidated
    Hbefore Hafter.
  exact (validate_unit_knowing_copying_observed [] rounds unused slots G Ls L
           copies Ls' kept before after
           (before_copied_holds_from_nothing rounds G Ls L Ls' kept before)
           (verdict_holds_from_nothing rounds unused slots G Ls' kept _ _ _
              Hvalidated)
           Hbefore Hafter).
Qed.
