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

(* The second check of a unit, [validate_unit_related], under renaming.

   This file is to be reviewed: the statements. It has no definition.

   [validate_unit_related] (FlambdaValidateRelatedSpec.v) checks a unit
   against the unit it came from where a lifting changes its exits. The
   last two statements say that it answers the same of a pair of terms
   and of the pair renamed. A renaming moves no symbol and no code id, so
   it leaves the imports, the names to remove and the value slots alone.
   The liftings and the continuations given for the loops are renamed
   with the terms ([rename_lifting], [rename_loopified]).

   The first two statements say that [lifted_in_turn_observed], the
   liftings made in turn without the tests of the exits and of the heap,
   keeps scope and commutes with renaming up to the names that the
   normalisations make. The third says when its test of static names,
   [lifted_observed_free_in], answers the same of the renamed term. The
   check tests that the code of both units is closed, and answers
   [Not_related] where it is not, so the statements about the check have
   no premise that the code is closed.

   The README.md of middle_end/flambda2/rocq/ explains the terms
   renaming, commutes with renaming and keeps scope. The proofs are in
   FlambdaValidateRelatedRenameProofs.v, which needs no review. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaContainerTypesSpec
  FlambdaSemanticsSpec FlambdaNominalSpec FlambdaBindersSpec
  FlambdaWellFormedSpec FlambdaUnusedStaticsSpec FlambdaLiftSpec
  FlambdaLoopifySpec FlambdaValidateSpec FlambdaValidatorEquivarianceSpec
  FlambdaImportsSpec FlambdaValidateImportsSpec FlambdaValidateRelatedSpec.
Import ListNotations.

(* ======================================================================== *)
(* The liftings made in turn without the two tests of the unit              *)
(* ======================================================================== *)

(* [lifted_in_turn_observed] keeps scope, as [lifted_in_turn] does. *)
Definition lifted_in_turn_observed_keeps_scope_statement : Prop :=
  ∀ (rounds : nat) (avoid : list continuation) (kept : list code_id)
    (Ls : list lifting),
    keeps_scope (lifted_in_turn_observed rounds avoid Ls kept).

(* [lifted_in_turn_observed] commutes with renaming up to the names that
   the normalisations make, in the form and under the premises of
   [lifted_in_turn_equivariant_up_to_statement]. *)
Definition lifted_in_turn_observed_equivariant_up_to_statement : Prop :=
  ∀ (r : renaming) (rounds : nat) (avoid : list continuation)
    (kept : list code_id) (Ls : list lifting),
    (∀ L : lifting,
      In L Ls ->
      among (unit_return (lifting_unit L)) avoid = true
      ∧ among (unit_exn (lifting_unit L)) avoid = true) ->
    ∀ (r1 : renaming) (e : expr),
      code_closed e = true ->
      renames_alike r r1 e ->
      rename_conts_alike r r1 avoid ->
      ∃ r' : renaming,
        renames_alike r r' (lifted_in_turn_observed rounds avoid Ls kept e)
        ∧ rename_conts_alike r r' avoid
        ∧ lifted_in_turn_observed rounds (map (rename_continuation r) avoid)
            (map (rename_lifting r) Ls) kept (rename_expr r1 e)
          = rename_expr r' (lifted_in_turn_observed rounds avoid Ls kept e).

(* Where the code is closed and [avoid] holds both continuations of the
   unit of each lifting, renaming the liftings and [avoid] by [r], and the
   term by an [r1] that renames [avoid] as [r] does, keeps the answer of
   [lifted_observed_free_in]. *)
Definition lifted_observed_free_in_renamed_alike_statement : Prop :=
  ∀ (r r1 : renaming) (statics : static_env) (rounds : nat)
    (avoid : list continuation) (Ls : list lifting) (kept : list code_id)
    (e : expr),
    (∀ L : lifting,
      In L Ls ->
      among (unit_return (lifting_unit L)) avoid = true
      ∧ among (unit_exn (lifting_unit L)) avoid = true) ->
    code_closed e = true ->
    rename_conts_alike r r1 avoid ->
    lifted_observed_free_in statics rounds
      (map (rename_continuation r) avoid) (map (rename_lifting r) Ls) kept
      (rename_expr r1 e)
    = lifted_observed_free_in statics rounds avoid Ls kept e.

(* ======================================================================== *)
(* The check                                                                *)
(* ======================================================================== *)

(* The check answers the same when the liftings, the continuations of the
   loops and the term after are renamed by [r], and the term before by an
   [r1] that renames as [r] does its free names and the continuations of
   the units of the liftings and of the loops. *)
Definition validate_unit_related_renamed_alike_statement : Prop :=
  ∀ (r r1 : renaming) (imports : list (symbol * import_class))
    (rounds : nat) (unused : dropped) (slots : list value_slot)
    (G : loopified) (Ls : list lifting) (kept : list code_id)
    (before after : expr),
    renames_alike r r1 before ->
    rename_conts_alike r r1 (unit_continuations Ls ++ map snd G) ->
    validate_unit_related imports rounds unused slots (rename_loopified r G)
      (map (rename_lifting r) Ls) kept (rename_expr r1 before)
      (rename_expr r after)
    = validate_unit_related imports rounds unused slots G Ls kept before
        after.

(* With one renaming: the check answers of the two units renamed what
   it answers of the two units. *)
Definition validate_unit_related_equivariant_statement : Prop :=
  ∀ (r : renaming) (imports : list (symbol * import_class)) (rounds : nat)
    (unused : dropped) (slots : list value_slot) (G : loopified)
    (Ls : list lifting) (kept : list code_id) (before after : expr),
    validate_unit_related imports rounds unused slots (rename_loopified r G)
      (map (rename_lifting r) Ls) kept (rename_expr r before)
      (rename_expr r after)
    = validate_unit_related imports rounds unused slots G Ls kept before
        after.
