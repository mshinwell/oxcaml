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

(* Proofs of the statements of FlambdaValidateRelatedRenamedSpec.v.
   Nothing here needs review.

   The test of the renaming is read back by forallb_forall. Where the
   check answers [Related_once_lifted], the test holds and the tidied
   check relates the unit before to the unit after renamed; the laws of
   FlambdaStaticNamesObserversSpec.v then take the renaming off the unit
   after, as it fixes each imported symbol. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaValueSpec
  FlambdaSemanticsSpec FlambdaHeapSpec FlambdaUnusedStaticsSpec
  FlambdaLoopifySpec FlambdaLiftSpec FlambdaImportsSpec FlambdaExitWorldSpec
  FlambdaObserversSpec FlambdaStaticNamesSpec FlambdaStaticNamesProofs
  FlambdaStaticNamesObserversSpec FlambdaStaticNamesObserversProofs
  FlambdaValidateRelatedSpec FlambdaValidateRelatedTidiedSpec
  FlambdaValidateRelatedTidiedProofs FlambdaValidateRelatedRenamedSpec.
Import ListNotations.

Theorem fixes_imports_iff : fixes_imports_iff_statement.
Proof.
  intros r imports. unfold fixes_imports. rewrite forallb_forall.
  split; intros Hfixed s Hin; specialize (Hfixed s Hin);
    [ apply Pos.eqb_eq; exact Hfixed | apply Pos.eqb_eq; exact Hfixed ].
Qed.

Theorem validate_unit_related_renamed_identity :
  validate_unit_related_renamed_identity_statement.
Proof.
  intros imports rounds unused slots G Ls kept before after.
  unfold validate_unit_related_renamed.
  replace (fixes_imports identity_static_renaming imports) with true.
  - rewrite relabel_expr_identity. reflexivity.
  - symmetry. apply fixes_imports_iff. intros s _. reflexivity.
Qed.

(* Where the check accepts, the renaming fixes each imported symbol and
   the tidied check accepts the unit before and the unit after
   renamed. *)
Lemma validate_unit_related_renamed_accepts (r : static_renaming)
    (imports : list (symbol * import_class)) (rounds : nat)
    (unused : dropped) (slots : list value_slot) (G : loopified)
    (Ls : list lifting) (kept : list code_id) (before after : expr) :
  validate_unit_related_renamed r imports rounds unused slots G Ls kept
    before after
  = Related_once_lifted ->
  (∀ s : symbol, s ∈ map fst imports -> relabel_symbol r s = s)
  ∧ validate_unit_related_tidied imports rounds unused slots G Ls kept
      before (relabel_expr r after)
    = Related_once_lifted.
Proof.
  unfold validate_unit_related_renamed.
  destruct (fixes_imports r imports)
    eqn:Hfixes;
    [ | discriminate ].
  intros Hrelated. split; [ | exact Hrelated ].
  apply fixes_imports_iff. exact Hfixes.
Qed.

Theorem validate_unit_related_renamed_under_observers :
  validate_unit_related_renamed_under_observers_statement.
Proof.
  intros r imports rounds unused slots G Ls kept before after Hchecked.
  destruct (validate_unit_related_renamed_accepts r imports rounds unused
              slots G Ls kept before after Hchecked)
    as [Himports Hrelated].
  apply (unit_under_observers_relabel_target r slots imports before after
           Himports).
  exact (validate_unit_related_tidied_under_observers imports rounds unused
           slots G Ls kept before _ Hrelated).
Qed.

Theorem validate_unit_related_renamed_sound :
  validate_unit_related_renamed_sound_statement.
Proof.
  intros r imports rounds unused slots G Ls kept before after Hchecked.
  destruct (validate_unit_related_renamed_accepts r imports rounds unused
              slots G Ls kept before after Hchecked)
    as [Himports Hrelated].
  apply (unit_observed_relabel_target r slots imports before after
           Himports).
  exact (validate_unit_related_tidied_sound imports rounds unused slots G Ls
           kept before _ Hrelated).
Qed.
