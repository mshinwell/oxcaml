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


(* The second check of a unit with a renaming of symbols and of code
   ids given, under a renaming of variables and of continuations.

   This file is to be reviewed: the statements. It has no definition.

   Two renamings are in this file. FlambdaNominalSpec.renaming acts on
   variables and on continuations, and moves no symbol and no code id.
   FlambdaStaticNamesSpec.static_renaming acts on symbols and on code
   ids, and moves no variable and no continuation. The three
   statements say what a [renaming] of variables and continuations
   does, at a [static_renaming] that stays the same.

   FlambdaStaticNamesSpec.relabel_expr at a [static_renaming] is a
   function on terms. It commutes with every [renaming] by an equation
   (FlambdaStaticNamesSpec.relabel_rename_expr_statement), and it keeps
   the free variables and continuations of a term and whether its code
   is closed. So it commutes with renaming and keeps scope, in the two
   forms of FlambdaValidatorEquivarianceSpec.v.

   FlambdaValidateRelatedRenamedSpec.validate_unit_related_renamed
   tests that its [static_renaming] fixes each symbol of the imports,
   and then asks
   FlambdaValidateRelatedTidiedSpec.validate_unit_related_tidied of the
   unit before and of the unit after relabelled. A [renaming] does not
   change that test. Where one [renaming] acts on the two units, on the
   continuations given for the loops and on the liftings, and every
   other argument is the same, [validate_unit_related_tidied] gives the
   same answer
   ([validate_unit_related_tidied_equivariant_statement] of
   FlambdaValidateRelatedTidiedRenameSpec.v). So, where one [renaming]
   acts on those same arguments, [validate_unit_related_renamed] gives
   the same answer, with no premise. The liftings and the continuations
   given for the loops hold continuations, and are renamed with the
   terms (FlambdaValidatorEquivarianceSpec.rename_lifting,
   [rename_loopified]).
   The proofs are in FlambdaValidateRelatedRenamedRenameProofs.v. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaSemanticsSpec
  FlambdaNominalSpec FlambdaUnusedStaticsSpec FlambdaLoopifySpec FlambdaLiftSpec
  FlambdaImportsSpec FlambdaValidatorEquivarianceSpec FlambdaStaticNamesSpec
  FlambdaValidateRelatedSpec FlambdaValidateRelatedRenamedSpec.
Import ListNotations.

(* A term relabelled by [s], with its variables and continuations
   renamed, is the term with them renamed, relabelled by [s]. *)
Definition relabel_expr_equivariant_statement : Prop :=
  ∀ s : static_renaming, rewrite_equivariant (relabel_expr s).

(* On a term whose code is closed, the code of the term relabelled by
   [s] is closed, and a variable or a continuation that is free in the
   term relabelled is free in the term. *)
Definition relabel_expr_keeps_scope_statement : Prop :=
  ∀ s : static_renaming, keeps_scope (relabel_expr s).

(* The one renaming [r] of variables and continuations is applied to
   the two units, to the continuations given for the loops and to the
   liftings. The renaming [s] of symbols and code ids and every other
   argument stay the same. Then the check gives the same answer as it
   gives of the two units, [G] and [Ls] with [r] not applied. *)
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
