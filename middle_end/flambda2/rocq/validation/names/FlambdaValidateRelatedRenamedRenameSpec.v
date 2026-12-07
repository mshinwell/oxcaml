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


(* Renaming variables and continuations preserves the second check's answer.

   A [renaming] (FlambdaRenamingSpec.v) moves variables and continuations
   only; a [static_renaming] (FlambdaStaticNamesSpec.v) moves symbols and
   code ids only. The statements say that [relabel_expr], the action of a
   [static_renaming] on a term, commutes with renaming and keeps scope, and
   that a [renaming] does not change the answer of
   [validate_unit_related_renamed]. The last follows from
   [validate_unit_related_tidied_equivariant_statement]
   (FlambdaValidateRelatedTidiedRenameSpec.v). The README.md of
   middle_end/flambda2/rocq/ explains the terms renaming, commutes with
   renaming and keeps scope. The proofs are in
   FlambdaValidateRelatedRenamedRenameProofs.v. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaSemanticsSpec
  FlambdaNominalSpec FlambdaUnusedStaticsSpec FlambdaLoopifySpec FlambdaLiftSpec
  FlambdaImportsSpec FlambdaValidatorEquivarianceSpec FlambdaStaticNamesSpec
  FlambdaValidateRelatedSpec FlambdaValidateRelatedRenamedSpec.
Import ListNotations.

(* Relabelling by [s] commutes with renaming. *)
Definition relabel_expr_equivariant_statement : Prop :=
  ∀ s : static_renaming, rewrite_equivariant (relabel_expr s).

(* Relabelling by [s] keeps scope. *)
Definition relabel_expr_keeps_scope_statement : Prop :=
  ∀ s : static_renaming, keeps_scope (relabel_expr s).

(* One renaming [r] of the two units, of the continuations given for the
   loops ([rename_loopified]) and of the liftings ([rename_lifting]) does
   not change the answer of the check, whatever [s] and the other arguments. *)
Definition validate_unit_related_renamed_equivariant_statement : Prop :=
  ∀ (r : renaming) (s : static_renaming)
    (imports : list (symbol * import_class)) (rounds : nat)
    (unused : dropped) (slots : list value_slot) (G : loopified)
    (Ls : list lifting) (kept : list code_id) (before after : expr),
    validate_unit_related_renamed s imports rounds unused slots
      (rename_loopified r G) (map (rename_lifting r) Ls) kept
      (rename_expr r before) (rename_expr r after)
    = validate_unit_related_renamed s imports rounds unused slots G Ls kept
        before after.
