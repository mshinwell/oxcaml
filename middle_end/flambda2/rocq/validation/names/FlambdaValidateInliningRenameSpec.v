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


(* Laws under renaming of the validation with inlining at chosen places.

   This file is to be reviewed: the statements. It has no definition.

   FlambdaValidateInliningSpec.v defines [validate_unit_inlining] and
   [validate_unit_knowing_inlining], which ask [validate_unit] and
   [validate_unit_knowing] of the term that [before_inlined] gives and of
   the term after. For each choice in turn, [inlined_in_turn] rewrites the
   calls at its places with [inline_calls_at], then applies
   [rename_apart_avoiding] to the term. The statements say that:
   - [inline_calls_at], [inlined_in_turn] and [before_inlined] keep scope;
   - [inlined_in_turn] commutes with renaming up to the names that it
     makes, with the second renaming doing to the continuations that the
     new names avoid what the first does ([equivariant_up_to_avoiding]);
   - so does [before_inlined], whose new names avoid the continuations of
     the units of the liftings and those given for the loops;
   - each of the two checks, and the test from the imports of its verdict
     ([verdict_holds_from], [verdict_knowing_holds_from]), answers the
     same of a pair of terms and of the pair renamed.
   They assume that the code of the term before is closed. A renaming moves
   no call, as a place is told by position. The loops and the liftings are
   renamed with the terms; every other argument is the same on both sides.
   The README.md of middle_end/flambda2/rocq/ explains the terms renaming,
   commutes with renaming, keeps scope and the term before.

   The proofs are in FlambdaValidateInliningRenameProofs.v, which needs no
   review. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaContainerTypesSpec
  FlambdaSemanticsSpec FlambdaNominalSpec FlambdaBindersSpec
  FlambdaUnusedStaticsSpec FlambdaLoopifySpec FlambdaLiftSpec
  FlambdaInlineCallsAtSpec FlambdaValidateSpec
  FlambdaValidatorEquivarianceSpec FlambdaValidateKnowingSpec
  FlambdaValidateImportsSpec FlambdaValidateInliningSpec.
Import ListNotations.

(* ======================================================================== *)
(* The inlining at chosen places                                            *)
(* ======================================================================== *)

Definition inline_calls_at_keeps_scope_statement : Prop :=
  ∀ (sites : list path) (K : calls_in_code),
    keeps_scope (inline_calls_at sites K).

(* ======================================================================== *)
(* The choices in turn                                                      *)
(* ======================================================================== *)

Definition inlined_in_turn_keeps_scope_statement : Prop :=
  ∀ (avoid : list continuation) (choices : list inlining_choice),
    keeps_scope (inlined_in_turn avoid choices).

Definition inlined_in_turn_equivariant_up_to_statement : Prop :=
  ∀ choices : list inlining_choice,
    equivariant_up_to_avoiding (fun avoid => inlined_in_turn avoid choices).

(* ======================================================================== *)
(* The term that the checks are given                                       *)
(* ======================================================================== *)

Definition before_inlined_keeps_scope_statement : Prop :=
  ∀ (choices : list inlining_choice) (G : loopified) (Ls : list lifting),
    keeps_scope (before_inlined choices G Ls).

(* For a renamed term, with the loops and the liftings renamed,
   [before_inlined] gives its result for the term under a second renaming,
   which renames the free names of that result, and the continuations of
   the units of the liftings and of the loops, as the first does. *)
Definition before_inlined_renamed_statement : Prop :=
  ∀ (r : renaming) (choices : list inlining_choice) (G : loopified)
    (Ls : list lifting) (before : expr),
    code_closed before = true ->
    ∃ r' : renaming,
      renames_alike r r' (before_inlined choices G Ls before)
      ∧ rename_conts_alike r r' (unit_continuations Ls ++ map snd G)
      ∧ before_inlined choices (rename_loopified r G)
          (map (rename_lifting r) Ls) (rename_expr r before)
        = rename_expr r' (before_inlined choices G Ls before).

(* ======================================================================== *)
(* The checks                                                               *)
(* ======================================================================== *)

(* Each check answers the same of a pair of terms and of the pair
   renamed, the loops and the liftings being renamed with them. *)
Definition validate_unit_inlining_equivariant_statement : Prop :=
  ∀ (r : renaming) (choices : list inlining_choice) (rounds : nat)
    (unused : dropped) (slots : list value_slot) (G : loopified)
    (Ls : list lifting) (kept : list code_id) (before after : expr),
    code_closed before = true ->
    validate_unit_inlining choices rounds unused slots
      (rename_loopified r G) (map (rename_lifting r) Ls) kept
      (rename_expr r before) (rename_expr r after)
    = validate_unit_inlining choices rounds unused slots G Ls kept
        before after.

Definition validate_unit_knowing_inlining_equivariant_statement : Prop :=
  ∀ (r : renaming) (choices : list inlining_choice) (rounds : nat)
    (unused : dropped) (slots : list value_slot) (G : loopified)
    (Ls : list lifting) (kept : list code_id) (before after : expr),
    code_closed before = true ->
    validate_unit_knowing_inlining choices rounds unused slots
      (rename_loopified r G) (map (rename_lifting r) Ls) kept
      (rename_expr r before) (rename_expr r after)
    = validate_unit_knowing_inlining choices rounds unused slots G Ls
        kept before after.

(* ======================================================================== *)
(* The tests from the imports                                               *)
(* ======================================================================== *)

(* The test from the imports ([verdict_holds_from]) answers the same of a
   pair of terms and of the pair renamed, when it is asked of the term that
   [before_inlined] gives and of the verdict of [validate_unit_inlining].
   The loops and the liftings are renamed with the terms. *)
Definition inlining_verdict_holds_from_equivariant_statement : Prop :=
  ∀ (r : renaming) (statics : static_env) (choices : list inlining_choice)
    (rounds : nat) (unused : dropped) (slots : list value_slot)
    (G : loopified) (Ls : list lifting) (kept : list code_id)
    (before after : expr),
    code_closed before = true ->
    verdict_holds_from statics rounds unused slots (rename_loopified r G)
      (map (rename_lifting r) Ls) kept
      (before_inlined choices (rename_loopified r G)
         (map (rename_lifting r) Ls) (rename_expr r before))
      (rename_expr r after)
      (validate_unit_inlining choices rounds unused slots
         (rename_loopified r G) (map (rename_lifting r) Ls) kept
         (rename_expr r before) (rename_expr r after))
    = verdict_holds_from statics rounds unused slots G Ls kept
        (before_inlined choices G Ls before) after
        (validate_unit_inlining choices rounds unused slots G Ls kept
           before after).

(* The same holds of [verdict_knowing_holds_from] and
   [validate_unit_knowing_inlining]. *)
Definition knowing_inlining_verdict_holds_from_equivariant_statement : Prop :=
  ∀ (r : renaming) (statics : static_env) (choices : list inlining_choice)
    (rounds : nat) (unused : dropped) (slots : list value_slot)
    (G : loopified) (Ls : list lifting) (kept : list code_id)
    (before after : expr),
    code_closed before = true ->
    verdict_knowing_holds_from statics rounds unused slots
      (rename_loopified r G) (map (rename_lifting r) Ls) kept
      (before_inlined choices (rename_loopified r G)
         (map (rename_lifting r) Ls) (rename_expr r before))
      (rename_expr r after)
      (validate_unit_knowing_inlining choices rounds unused slots
         (rename_loopified r G) (map (rename_lifting r) Ls) kept
         (rename_expr r before) (rename_expr r after))
    = verdict_knowing_holds_from statics rounds unused slots G Ls kept
        (before_inlined choices G Ls before) after
        (validate_unit_knowing_inlining choices rounds unused slots G Ls
           kept before after).
