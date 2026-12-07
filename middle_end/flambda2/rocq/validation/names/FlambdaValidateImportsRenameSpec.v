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

(* The tests of the validation from the imports, under renaming.

   This file is to be reviewed: the statements. It has no definition.

   The tests are those of FlambdaValidateImportsSpec.v, which decide
   whether a verdict of [validate_unit], or of [validate_unit_knowing],
   holds of the unit run from a static environment. Each statement says
   that a test gives the same answer of the renamed terms as of the terms.
   The last two are the case of the verdicts that the two validations give.
   The README.md of middle_end/flambda2/rocq/ explains renaming.

   A renaming moves no symbol and no code id, and the static environment,
   the names to remove and the value slots are the same on both sides. The
   liftings, which say what the validation is to lift, and the
   continuations given for the loops are renamed with the terms
   ([rename_lifting], [rename_loopified]). Some tests go through rounds
   that make names (FlambdaRenameApartSpec.rename_apart_avoiding), among
   them [lifted_holds_from], [verdict_holds_from] and
   [verdict_knowing_holds_from]. These rounds commute with renaming up to
   the names that they make where the code of the term is closed, and the
   statements of those tests assume it. Where the liftings are renamed by
   [r] and the term by a second renaming [r1], the statements assume that
   [r1] renames as [r] does the continuations to avoid and, for the tests
   of a verdict, the free names of the term before.

   The proofs are in FlambdaValidateImportsRenameProofs.v, which needs no
   review. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaContainerTypesSpec
  FlambdaSemanticsSpec FlambdaNominalSpec FlambdaBindersSpec
  FlambdaWellFormedSpec FlambdaUnusedStaticsSpec
  FlambdaUnusedHeadStaticsSpec FlambdaLiftSpec FlambdaLoopifySpec
  FlambdaValidateSpec FlambdaValidatorEquivarianceSpec
  FlambdaValidateKnowingSpec FlambdaImportsSpec FlambdaValidateImportsSpec.
Import ListNotations.

(* ======================================================================== *)
(* The tests that read the static names of a term                           *)
(* ======================================================================== *)

(* [static_names_free_in], whether a static environment binds no symbol
   and no code id that a term binds, answers the same of the term
   renamed. *)
Definition static_names_free_in_equivariant_statement : Prop :=
  ∀ (r : renaming) (statics : static_env) (e : expr),
    static_names_free_in statics (rename_expr r e)
    = static_names_free_in statics e.

(* The same for [head_free_in], of the names that the groups at the head
   of a term bind. *)
Definition head_free_in_equivariant_statement : Prop :=
  ∀ (r : renaming) (statics : static_env) (e : expr),
    head_free_in statics (rename_expr r e) = head_free_in statics e.

(* The same for [head_removal_free_in], which is [head_free_in] of the
   term where [drop_head_statics] gives a term, and true otherwise. *)
Definition head_removal_free_in_equivariant_statement : Prop :=
  ∀ (r : renaming) (statics : static_env) (D : dropped) (e : expr),
    head_removal_free_in statics D (rename_expr r e)
    = head_removal_free_in statics D e.

(* ======================================================================== *)
(* The tests along the rounds                                               *)
(* ======================================================================== *)

(* [demote_and_tidy_known_free_in], the test of the rounds of
   FlambdaValidateSpec.demote_and_tidy_known that end the liftings made in
   turn. These rounds make no name, and the statement has no premise. *)
Definition demote_and_tidy_known_free_in_equivariant_statement : Prop :=
  ∀ (r : renaming) (statics : static_env) (rounds : nat) (e : expr),
    demote_and_tidy_known_free_in statics rounds (rename_expr r e)
    = demote_and_tidy_known_free_in statics rounds e.

(* [known_free_in], the test of the rounds that use what the unit binds
   its symbols to. The continuations to avoid are renamed with the
   term. *)
Definition known_free_in_equivariant_statement : Prop :=
  ∀ (r : renaming) (statics : static_env) (rounds : nat)
    (avoid : list continuation) (kept : list code_id) (e : expr),
    code_closed e = true ->
    known_free_in statics rounds (map (rename_continuation r) avoid) kept
      (rename_expr r e)
    = known_free_in statics rounds avoid kept e.

(* The same for the rounds of FlambdaValidateSpec.normalise_lifted. *)
Definition normalise_lifted_free_in_equivariant_statement : Prop :=
  ∀ (r : renaming) (statics : static_env) (rounds : nat)
    (avoid : list continuation) (kept : list code_id) (e : expr),
    code_closed e = true ->
    normalise_lifted_free_in statics rounds
      (map (rename_continuation r) avoid) kept (rename_expr r e)
    = normalise_lifted_free_in statics rounds avoid kept e.

(* The same for the rounds of FlambdaValidateSpec.normalise_lifted_calling,
   for either value of [calling]. Where [calling] is true, the rounds also
   make direct the calls of the closures that a [Let] makes. *)
Definition known_calling_free_in_equivariant_statement : Prop :=
  ∀ (r : renaming) (statics : static_env) (calling : bool) (rounds : nat)
    (avoid : list continuation) (kept : list code_id) (e : expr),
    code_closed e = true ->
    known_calling_free_in statics calling rounds
      (map (rename_continuation r) avoid) kept (rename_expr r e)
    = known_calling_free_in statics calling rounds avoid kept e.

Definition normalise_lifted_calling_free_in_equivariant_statement : Prop :=
  ∀ (r : renaming) (statics : static_env) (calling : bool) (rounds : nat)
    (avoid : list continuation) (kept : list code_id) (e : expr),
    code_closed e = true ->
    normalise_lifted_calling_free_in statics calling rounds
      (map (rename_continuation r) avoid) kept (rename_expr r e)
    = normalise_lifted_calling_free_in statics calling rounds avoid kept e.

(* The same for the rounds of FlambdaValidateSpec.normalise_lifted_own, for
   every value of [calling] and [own]. Where [own] is true, the rounds also
   use what [my_closure] is known to be from its code. *)
Definition known_own_free_in_equivariant_statement : Prop :=
  ∀ (r : renaming) (statics : static_env) (calling own : bool) (rounds : nat)
    (avoid : list continuation) (kept : list code_id) (e : expr),
    code_closed e = true ->
    known_own_free_in statics calling own rounds
      (map (rename_continuation r) avoid) kept (rename_expr r e)
    = known_own_free_in statics calling own rounds avoid kept e.

Definition normalise_lifted_own_free_in_equivariant_statement : Prop :=
  ∀ (r : renaming) (statics : static_env) (calling own : bool) (rounds : nat)
    (avoid : list continuation) (kept : list code_id) (e : expr),
    code_closed e = true ->
    normalise_lifted_own_free_in statics calling own rounds
      (map (rename_continuation r) avoid) kept (rename_expr r e)
    = normalise_lifted_own_free_in statics calling own rounds avoid kept e.

(* [lifted_free_in], the test of the liftings made in turn. The liftings
   and the continuations to avoid, which include those of the units of the
   liftings, are renamed by [r], and the term by [r1]. *)
Definition lifted_free_in_renamed_alike_statement : Prop :=
  ∀ (r r1 : renaming) (statics : static_env) (rounds : nat)
    (avoid : list continuation) (Ls : list lifting) (kept : list code_id)
    (e : expr),
    (∀ L : lifting,
      In L Ls ->
      among (unit_return (lifting_unit L)) avoid = true
      ∧ among (unit_exn (lifting_unit L)) avoid = true) ->
    code_closed e = true ->
    rename_conts_alike r r1 avoid ->
    lifted_free_in statics rounds (map (rename_continuation r) avoid)
      (map (rename_lifting r) Ls) kept (rename_expr r1 e)
    = lifted_free_in statics rounds avoid Ls kept e.

(* [statics_first_free_in], the test of the static bindings taken to the
   head of a term for the unit of the first lifting. The liftings are
   renamed by [r], and the term by [r1]. *)
Definition statics_first_free_in_renamed_alike_statement : Prop :=
  ∀ (r r1 : renaming) (statics : static_env) (Ls : list lifting) (e : expr),
    rename_conts_alike r r1 (unit_continuations Ls) ->
    statics_first_free_in statics (map (rename_lifting r) Ls)
      (rename_expr r1 e)
    = statics_first_free_in statics Ls e.

(* ======================================================================== *)
(* The tests of a verdict                                                   *)
(* ======================================================================== *)

(* [holds_from], the test of a verdict that does not lift. It reads only
   the term after, normalised and tidied by rewrites that make no name. *)
Definition holds_from_equivariant_statement : Prop :=
  ∀ (r : renaming) (statics : static_env) (rounds : nat)
    (kept : list code_id) (after : expr) (v : validation),
    holds_from statics rounds kept (rename_expr r after) v
    = holds_from statics rounds kept after v.

(* [lifted_holds_from], the test of the verdict that lifts. The term
   before is renamed by [r1]; the liftings, the continuations of the loops
   and the term after are renamed by [r]. *)
Definition lifted_holds_from_renamed_alike_statement : Prop :=
  ∀ (r r1 : renaming) (statics : static_env) (rounds : nat)
    (unused : dropped) (slots : list value_slot) (G : loopified)
    (Ls : list lifting) (kept : list code_id) (before after : expr),
    code_closed before = true ->
    renames_alike r r1 before ->
    rename_conts_alike r r1 (unit_continuations Ls ++ map snd G) ->
    lifted_holds_from statics rounds unused slots (rename_loopified r G)
      (map (rename_lifting r) Ls) kept (rename_expr r1 before)
      (rename_expr r after)
    = lifted_holds_from statics rounds unused slots G Ls kept before after.

(* [verdict_holds_from], of any verdict given: [lifted_holds_from] for the
   verdict that lifts and [holds_from] for the others. *)
Definition verdict_holds_from_renamed_alike_statement : Prop :=
  ∀ (r r1 : renaming) (statics : static_env) (rounds : nat)
    (unused : dropped) (slots : list value_slot) (G : loopified)
    (Ls : list lifting) (kept : list code_id) (before after : expr)
    (v : validation),
    code_closed before = true ->
    renames_alike r r1 before ->
    rename_conts_alike r r1 (unit_continuations Ls ++ map snd G) ->
    verdict_holds_from statics rounds unused slots (rename_loopified r G)
      (map (rename_lifting r) Ls) kept (rename_expr r1 before)
      (rename_expr r after) v
    = verdict_holds_from statics rounds unused slots G Ls kept before after v.

(* The same with one renaming. *)
Definition verdict_holds_from_equivariant_statement : Prop :=
  ∀ (r : renaming) (statics : static_env) (rounds : nat) (unused : dropped)
    (slots : list value_slot) (G : loopified) (Ls : list lifting)
    (kept : list code_id) (before after : expr) (v : validation),
    code_closed before = true ->
    verdict_holds_from statics rounds unused slots (rename_loopified r G)
      (map (rename_lifting r) Ls) kept (rename_expr r before)
      (rename_expr r after) v
    = verdict_holds_from statics rounds unused slots G Ls kept before after v.

(* The same for [verdict_knowing_holds_from], which applies the test to the
   two terms that [validate_unit_knowing] gives [validate_unit]. The rounds
   that compute the first of them make names. *)
Definition verdict_knowing_holds_from_equivariant_statement : Prop :=
  ∀ (r : renaming) (statics : static_env) (rounds : nat) (unused : dropped)
    (slots : list value_slot) (G : loopified) (Ls : list lifting)
    (kept : list code_id) (before after : expr) (v : validation),
    code_closed before = true ->
    verdict_knowing_holds_from statics rounds unused slots
      (rename_loopified r G) (map (rename_lifting r) Ls) kept
      (rename_expr r before) (rename_expr r after) v
    = verdict_knowing_holds_from statics rounds unused slots G Ls kept
        before after v.

(* The same with two renamings, in the form of
   [verdict_holds_from_renamed_alike_statement]. *)
Definition verdict_knowing_holds_from_renamed_alike_statement : Prop :=
  ∀ (r r1 : renaming) (statics : static_env) (rounds : nat)
    (unused : dropped) (slots : list value_slot) (G : loopified)
    (Ls : list lifting) (kept : list code_id) (before after : expr)
    (v : validation),
    code_closed before = true ->
    renames_alike r r1 before ->
    rename_conts_alike r r1 (unit_continuations Ls ++ map snd G) ->
    verdict_knowing_holds_from statics rounds unused slots
      (rename_loopified r G) (map (rename_lifting r) Ls) kept
      (rename_expr r1 before) (rename_expr r after) v
    = verdict_knowing_holds_from statics rounds unused slots G Ls kept
        before after v.

(* ======================================================================== *)
(* The verdict that the validation gives                                    *)
(* ======================================================================== *)

(* Where the code of the term before is closed, whether the verdict that
   [validate_unit] gives holds of the unit run from a static environment
   does not change when the two terms, the liftings and the continuations
   of the loops are renamed. *)
Definition validate_unit_holds_from_equivariant_statement : Prop :=
  ∀ (r : renaming) (statics : static_env) (rounds : nat) (unused : dropped)
    (slots : list value_slot) (G : loopified) (Ls : list lifting)
    (kept : list code_id) (before after : expr),
    code_closed before = true ->
    verdict_holds_from statics rounds unused slots (rename_loopified r G)
      (map (rename_lifting r) Ls) kept (rename_expr r before)
      (rename_expr r after)
      (validate_unit rounds unused slots (rename_loopified r G)
         (map (rename_lifting r) Ls) kept (rename_expr r before)
         (rename_expr r after))
    = verdict_holds_from statics rounds unused slots G Ls kept before after
        (validate_unit rounds unused slots G Ls kept before after).

(* The same for [validate_unit_knowing]. *)
Definition validate_unit_knowing_holds_from_equivariant_statement : Prop :=
  ∀ (r : renaming) (statics : static_env) (rounds : nat) (unused : dropped)
    (slots : list value_slot) (G : loopified) (Ls : list lifting)
    (kept : list code_id) (before after : expr),
    code_closed before = true ->
    verdict_knowing_holds_from statics rounds unused slots
      (rename_loopified r G) (map (rename_lifting r) Ls) kept
      (rename_expr r before) (rename_expr r after)
      (validate_unit_knowing rounds unused slots (rename_loopified r G)
         (map (rename_lifting r) Ls) kept (rename_expr r before)
         (rename_expr r after))
    = verdict_knowing_holds_from statics rounds unused slots G Ls kept
        before after
        (validate_unit_knowing rounds unused slots G Ls kept before after).
