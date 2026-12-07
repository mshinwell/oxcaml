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


(* Proofs of the statements of FlambdaValidateRelatedTidiedRenameSpec.v.
   Nothing here needs review.

   Each of the three rewrites that tidy a term commutes with renaming
   by an equation and keeps scope, so the three in turn do both, the
   second by the law that composes two rewrites that keep scope. The
   test that the code of the two units is closed answers the same of
   the two units renamed, and the check of the two units tidied answers
   the same of the two renamed, by the law of renaming of
   [validate_unit_related]. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaSemanticsSpec
  FlambdaBindersSpec FlambdaNominalSpec FlambdaAlphaSpec FlambdaAlphaProofs
  FlambdaNormaliseSpec FlambdaExpandSetsSpec FlambdaExpandSetsNamesSpec
  FlambdaExpandSetsNamesProofs FlambdaForgetVersionsSpec
  FlambdaUnusedStaticsSpec FlambdaLoopifySpec FlambdaLiftSpec
  FlambdaImportsSpec FlambdaValidatorEquivarianceSpec
  FlambdaValidatorEquivarianceProofs FlambdaKeepsScopeSpec
  FlambdaKeepsScopeProofs FlambdaForgetVersionsRenameSpec
  FlambdaForgetVersionsRenameProofs FlambdaValidateRelatedSpec
  FlambdaValidateRelatedRenameSpec FlambdaValidateRelatedRenameProofs
  FlambdaValidateRelatedTidiedSpec FlambdaValidateRelatedTidiedRenameSpec.
Import ListNotations.

Theorem tidied_for_related_equivariant :
  tidied_for_related_equivariant_statement.
Proof.
  intros r e. unfold tidied_for_related.
  rewrite (expand_sets_equivariant r e),
    (drop_deleted_code_equivariant r (expand_sets e)),
    (forget_versions_equivariant r (drop_deleted_code (expand_sets e))).
  reflexivity.
Qed.

Theorem tidied_for_related_keeps_scope :
  tidied_for_related_keeps_scope_statement.
Proof.
  exact (keeps_scope_compose (fun e => drop_deleted_code (expand_sets e))
           forget_versions
           (keeps_scope_compose expand_sets drop_deleted_code
              expand_sets_keeps_scope drop_deleted_code_keeps_scope)
           forget_versions_keeps_scope).
Qed.

Theorem validate_unit_related_tidied_equivariant :
  validate_unit_related_tidied_equivariant_statement.
Proof.
  intros r imports rounds unused slots G Ls kept before after.
  unfold validate_unit_related_tidied.
  rewrite (code_closed_equivariant r before),
    (code_closed_equivariant r after),
    (tidied_for_related_equivariant r before),
    (tidied_for_related_equivariant r after),
    validate_unit_related_equivariant.
  reflexivity.
Qed.
