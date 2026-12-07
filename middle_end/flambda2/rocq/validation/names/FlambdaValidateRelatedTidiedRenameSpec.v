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

(* Renaming units, loop continuations and liftings preserves the tidied check.

   Tidying is [tidied_for_related] (FlambdaValidateRelatedTidiedSpec.v):
   [expand_sets], [drop_deleted_code] and [forget_versions], in that
   order. Each of the three commutes with renaming and keeps scope, by
   statements in FlambdaExpandSetsNamesSpec.v,
   FlambdaValidatorEquivarianceSpec.v, FlambdaKeepsScopeSpec.v and
   FlambdaForgetVersionsRenameSpec.v, so tidying does both. If the code
   of both units is closed, [validate_unit_related_tidied] asks
   [validate_unit_related] of the units tidied; otherwise it answers
   [Not_related]. A renaming does not change whether code is closed.
   One renaming of both units, the continuations given for the loops and
   the liftings does not change the answer of [validate_unit_related]
   ([validate_unit_related_equivariant_statement],
   FlambdaValidateRelatedRenameSpec.v).

   A renaming ([renaming], FlambdaRenamingSpec.v) acts on variables and
   continuations only, so the imports, the names to remove, the value
   slots and the code ids kept are not renamed. The liftings and the
   continuations given for the loops are renamed with the terms
   ([rename_lifting], [rename_loopified]). The README.md of
   middle_end/flambda2/rocq/ explains the terms renaming, commutes with
   renaming and keeps scope. The proofs are in
   FlambdaValidateRelatedTidiedRenameProofs.v. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaSemanticsSpec
  FlambdaNominalSpec FlambdaUnusedStaticsSpec FlambdaLoopifySpec FlambdaLiftSpec
  FlambdaImportsSpec FlambdaValidatorEquivarianceSpec
  FlambdaValidateRelatedSpec FlambdaValidateRelatedTidiedSpec.
Import ListNotations.

(* Tidying commutes with renaming. *)
Definition tidied_for_related_equivariant_statement : Prop :=
  rewrite_equivariant tidied_for_related.

(* Tidying keeps scope. *)
Definition tidied_for_related_keeps_scope_statement : Prop :=
  keeps_scope tidied_for_related.

(* When the renaming [r] acts on the two units, the continuations given
   for the loops and the liftings, and every other argument is the same,
   the check gives the same answer as on the arguments not renamed. *)
Definition validate_unit_related_tidied_equivariant_statement : Prop :=
  ∀ (r : renaming) (imports : list (symbol * import_class)) (rounds : nat)
    (unused : dropped) (slots : list value_slot) (G : loopified)
    (Ls : list lifting) (kept : list code_id) (before after : expr),
    validate_unit_related_tidied imports rounds unused slots
      (rename_loopified r G) (map (rename_lifting r) Ls) kept
      (rename_expr r before) (rename_expr r after)
    = validate_unit_related_tidied imports rounds unused slots G Ls kept
        before after.
