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

(* Proofs of the statements of FlambdaValidateRelatedRenamedRenameSpec.v.
   Nothing here needs review.

   The action of a renaming of symbols and code ids commutes with a
   renaming of variables and continuations by an equation, and keeps
   the free names of a term and whether its code is closed. The check
   tests the renaming of symbols against the imports alone, and then
   asks the tidied check, whose law of renaming gives the rest. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaSemanticsSpec
  FlambdaBindersSpec FlambdaNominalSpec FlambdaUnusedStaticsSpec
  FlambdaLoopifySpec FlambdaLiftSpec FlambdaImportsSpec
  FlambdaValidatorEquivarianceSpec FlambdaStaticNamesSpec
  FlambdaStaticNamesProofs FlambdaValidateRelatedSpec
  FlambdaValidateRelatedTidiedSpec FlambdaValidateRelatedTidiedRenameSpec
  FlambdaValidateRelatedTidiedRenameProofs FlambdaValidateRelatedRenamedSpec
  FlambdaValidateRelatedRenamedRenameSpec.
Import ListNotations.

Theorem relabel_expr_equivariant : relabel_expr_equivariant_statement.
Proof. intros s r e. apply relabel_rename_expr. Qed.

Theorem relabel_expr_keeps_scope : relabel_expr_keeps_scope_statement.
Proof.
  intros s e Hclosed.
  destruct (relabel_free_names s e) as [Hvariables Hcontinuations].
  rewrite relabel_code_closed, Hvariables, Hcontinuations.
  split; [ exact Hclosed | ].
  split; intros name Hamong; exact Hamong.
Qed.

Theorem validate_unit_related_renamed_equivariant :
  validate_unit_related_renamed_equivariant_statement.
Proof.
  intros r s imports rounds unused slots G Ls kept before after.
  unfold validate_unit_related_renamed.
  destruct (fixes_imports s imports); [ | reflexivity ].
  rewrite relabel_rename_expr.
  apply validate_unit_related_tidied_equivariant.
Qed.
