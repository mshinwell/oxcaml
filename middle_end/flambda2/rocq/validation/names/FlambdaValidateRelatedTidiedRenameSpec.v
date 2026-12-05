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

(* The second check of a unit, asked of the two units tidied, under
   renaming.

   This file is to be reviewed: the statements. It has no definition.

   FlambdaValidateRelatedTidiedSpec.tidied_for_related is three rewrites
   one after another: FlambdaExpandSetsSpec.expand_sets,
   FlambdaNormaliseSpec.drop_deleted_code and
   FlambdaForgetVersionsSpec.forget_versions. Each commutes with every
   renaming by an equation and keeps scope
   (FlambdaExpandSetsNamesSpec.v, FlambdaValidatorEquivarianceSpec.v
   and FlambdaKeepsScopeSpec.v, FlambdaForgetVersionsRenameSpec.v). So
   [tidied_for_related] does both.
   FlambdaValidateRelatedTidiedSpec.validate_unit_related_tidied tests
   that the code of the two units given is closed, and then asks
   FlambdaValidateRelatedSpec.validate_unit_related of the two units
   tidied. A renaming does not change that test. Where one renaming
   acts on the two units, on the continuations given for the loops and
   on the liftings, and every other argument is the same,
   [validate_unit_related] gives the same answer
   ([validate_unit_related_equivariant_statement] of
   FlambdaValidateRelatedRenameSpec.v). So, where one renaming acts on
   those same arguments, [validate_unit_related_tidied] gives the same
   answer, with no premise.

   What a renaming is here: FlambdaNominalSpec.renaming, which acts on
   variables and on continuations. It moves no symbol and no code id:
   the imports, the names to remove, the value slots and the code ids
   kept are the same on the two sides. The liftings and the
   continuations given for the loops hold continuations, and are
   renamed with the terms
   (FlambdaValidatorEquivarianceSpec.rename_lifting, [rename_loopified]).
   The proofs are in FlambdaValidateRelatedTidiedRenameProofs.v. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaSemanticsSpec
  FlambdaNominalSpec FlambdaUnusedStaticsSpec FlambdaLoopifySpec FlambdaLiftSpec
  FlambdaImportsSpec FlambdaValidatorEquivarianceSpec
  FlambdaValidateRelatedSpec FlambdaValidateRelatedTidiedSpec.
Import ListNotations.

(* The tidying of a renamed term is the tidying of the term, renamed. *)
Definition tidied_for_related_equivariant_statement : Prop :=
  rewrite_equivariant tidied_for_related.

(* On a term whose code is closed, the code of the term tidied is
   closed, and a variable or a continuation that is free in the term
   tidied is free in the term. *)
Definition tidied_for_related_keeps_scope_statement : Prop :=
  keeps_scope tidied_for_related.

(* Where the renaming [r] acts on the two units, on the continuations
   given for the loops and on the liftings, and every other argument is
   the same, the check gives the answer that it gives of the two
   units. *)
Definition validate_unit_related_tidied_equivariant_statement : Prop :=
  ∀ (r : renaming) (imports : list (symbol * import_class)) (rounds : nat)
    (unused : dropped) (slots : list value_slot) (G : loopified)
    (Ls : list lifting) (kept : list code_id) (before after : expr),
    validate_unit_related_tidied imports rounds unused slots
      (rename_loopified r G) (map (rename_lifting r) Ls) kept
      (rename_expr r before) (rename_expr r after)
    = validate_unit_related_tidied imports rounds unused slots G Ls kept
        before after.
