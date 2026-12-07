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


(* Proofs of the statements of FlambdaValidateRelatedTidiedSpec.v.
   Nothing here needs review.

   The term tidied is equivalent to the term under all environments, by
   the equivalences of the three rewrites composed. So the unit before
   refines the unit before tidied, and the unit after tidied refines the
   unit after, under observers; the check gives the relation of the two
   units tidied, and the three compose by transitivity. The statement
   at the worlds follows from the statement under observers, since the
   check tests that the code of the two units given is closed. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaValueSpec
  FlambdaSemanticsSpec FlambdaSemanticsLawsProofs FlambdaHeapSpec
  FlambdaBindersSpec FlambdaNormaliseSpec FlambdaNormaliseProofs
  FlambdaExpandSetsSpec FlambdaExpandSetsProofs FlambdaForgetVersionsSpec
  FlambdaForgetVersionsProofs FlambdaValidateProofs FlambdaUnusedStaticsSpec
  FlambdaLoopifySpec FlambdaLiftSpec FlambdaImportsSpec FlambdaExitWorldSpec
  FlambdaObserversSpec FlambdaObserversProofs FlambdaValidateRelatedSpec
  FlambdaValidateRelatedProofs FlambdaValidateObservedProofs
  FlambdaValidateRelatedTidiedSpec.
Import ListNotations.

Theorem tidied_for_related_equivalent : tidied_for_related_equivalent_statement.
Proof.
  intros e. unfold tidied_for_related.
  apply (expr_equivalent_trans _ _ _ (expand_sets_equivalent e)).
  apply (expr_equivalent_trans _ _ _
    (drop_deleted_code_equivalent (expand_sets e))).
  apply forget_versions_equivalent.
Qed.

(* Where the check accepts, the code of the two units given is closed
   and [validate_unit_related] accepts the two units tidied. *)
Lemma validate_unit_related_tidied_accepts
    (imports : list (symbol * import_class)) (rounds : nat)
    (unused : dropped) (slots : list value_slot) (G : loopified)
    (Ls : list lifting) (kept : list code_id) (before after : expr) :
  validate_unit_related_tidied imports rounds unused slots G Ls kept before
    after
  = Related_once_lifted ->
  code_closed before = true
  ∧ code_closed after = true
  ∧ validate_unit_related imports rounds unused slots G Ls kept
      (tidied_for_related before) (tidied_for_related after)
    = Related_once_lifted.
Proof.
  unfold validate_unit_related_tidied.
  destruct (code_closed before) eqn:Hbefore; [ | discriminate ].
  destruct (code_closed after) eqn:Hafter; [ | discriminate ].
  intros Hrelated. auto.
Qed.

Theorem validate_unit_related_tidied_under_observers :
  validate_unit_related_tidied_under_observers_statement.
Proof.
  intros imports rounds unused slots G Ls kept before after Hchecked.
  destruct (validate_unit_related_tidied_accepts imports rounds unused slots
              G Ls kept before after Hchecked)
    as (_ & _ & Hrelated).
  apply (refines_under_observers_trans _ _ _ _ _ (tidied_for_related before)).
  { apply expr_refines_under_observers, expr_equivalent_refines.
    apply tidied_for_related_equivalent. }
  apply (refines_under_observers_trans _ _ _ _ _ (tidied_for_related after)).
  { exact (validate_unit_related_under_observers imports rounds unused slots
             G Ls kept _ _ Hrelated). }
  apply expr_refines_under_observers, expr_equivalent_refines,
    expr_equivalent_sym.
  apply tidied_for_related_equivalent.
Qed.

Theorem validate_unit_related_tidied_sound :
  validate_unit_related_tidied_sound_statement.
Proof.
  intros imports rounds unused slots G Ls kept before after Hchecked.
  destruct (validate_unit_related_tidied_accepts imports rounds unused slots
              G Ls kept before after Hchecked)
    as (Hbefore & Hafter & _).
  apply (under_observers_observed imports slots before after Hbefore Hafter).
  exact (validate_unit_related_tidied_under_observers imports rounds unused
           slots G Ls kept before after Hchecked).
Qed.
