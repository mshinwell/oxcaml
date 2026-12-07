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

(* The validation run a second time, following aliases with known closures.

   This file is to be reviewed: the definitions and the statements.

   [validate_unit] (FlambdaValidateSpec.v) follows aliases, in its rounds
   and where it tidies the terms ([tidied_before]), with the function of
   FlambdaAliasesSpec.v, which knows nothing of what a symbol is bound to.
   The function of FlambdaEnvAliasesFollowSpec.v knows the closures that
   the static bindings in sight bind symbols to, and some closures that a
   [Let] binds. With them it can make a call of unknown arity direct,
   replace the projection of a value slot by what the slot holds, and
   replace the projection of a function slot from such a symbol by the
   symbol that its set names for that slot.

   If [validate_unit] fails, [validate_unit_knowing] asks it again on the
   two terms normalised by rounds each preceded by the second function
   ([normalise_knowing]); the CR below says why the second function does
   not replace the first. The guesses that the test of
   middle_end/flambda2/tests/semantics/ passes to it (the static bindings
   to remove, the loops, the liftings and the value slots) are not
   trusted.

   The README.md of middle_end/flambda2/rocq/ explains the terms
   validation, round, refinement and renaming. The proofs are in
   FlambdaValidateKnowingProofs.v. *)

(* CR mshinwell: the function of FlambdaAliasesSpec.v stays in the
   rounds and in the tidying of the two terms
   (FlambdaValidateSpec.tidied_before, tidied_after), and the
   validation is asked a second time with the new one in front of
   each round. The first can go, and the new one take its place in
   both, when two things are done. The normalisation of
   the term after is to reach what that of the term before reaches on
   indirect_higher_order.fl once the calls are direct, or the term
   before is to keep the calls that Simplify kept (the list of code
   that is not to be inlined), so that the example is validated with
   the new function alone. And the pass for loops
   (FlambdaLoopAliasesSpec.v), which is written with the typing
   environment of FlambdaAliasesSpec.v, is to be written with what the
   new function knows. *)

From Stdlib Require Import ZArith List.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaSemanticsSpec
  FlambdaNominalSpec FlambdaBindersSpec FlambdaNormaliseSpec
  FlambdaUnusedStaticsSpec FlambdaLiftSpec FlambdaLoopifySpec
  FlambdaValidateSpec FlambdaValidatorEquivarianceSpec.
From OxCamlFlambda2Types Require FlambdaEnvAliasesFollowSpec.
Import ListNotations.

(* Follows aliases in the term, then afresh in the body of each piece of
   code that it binds ([rewrite_code], which keeps a body as it is if the
   rewrite changes whether it binds something static). *)
Definition follow_aliases_knowing (e : expr) : expr :=
  rewrite_code
    (FlambdaEnvAliasesFollowSpec.follow_aliases
       FlambdaEnvAliasesFollowSpec.Known.empty)
    (FlambdaEnvAliasesFollowSpec.follow_aliases
       FlambdaEnvAliasesFollowSpec.Known.empty e).

(* A round preceded by [follow_aliases_knowing]. *)
Definition knowing_round (round : expr -> expr) (e : expr) : expr :=
  round (follow_aliases_knowing e).

Definition normalise_knowing (round : expr -> expr) (rounds : nat)
    (e : expr) : expr :=
  iterate rounds (knowing_round round) e.

(* With a round that refines, [normalise_knowing] refines the term; with a
   round that is an equivalence, it gives an equivalent term. *)
Definition normalise_knowing_refines_statement : Prop :=
  ∀ (round : expr -> expr) (rounds : nat) (e : expr),
    (∀ e : expr, expr_refines e (round e)) ->
    expr_refines e (normalise_knowing round rounds e).

Definition normalise_knowing_equivalent_statement : Prop :=
  ∀ (round : expr -> expr) (rounds : nat) (e : expr),
    (∀ e : expr, expr_equivalent e (round e)) ->
    expr_equivalent e (normalise_knowing round rounds e).

(* If the round of the term before refines every term and that of the term
   after is an equivalence on every term, a refinement between the
   normalised terms holds between the terms, for a unit run on its own and
   under all environments. *)
Definition validate_knowing_sound_statement : Prop :=
  ∀ (round_before round_after : expr -> expr) (rounds : nat)
    (before after : expr),
    (∀ e : expr, expr_refines e (round_before e)) ->
    (∀ e : expr, expr_equivalent e (round_after e)) ->
    program_refines (normalise_knowing round_before rounds before)
      (normalise_knowing round_after rounds after) ->
    program_refines before after.

Definition validate_knowing_sound_everywhere_statement : Prop :=
  ∀ (round_before round_after : expr -> expr) (rounds : nat)
    (before after : expr),
    (∀ e : expr, expr_refines e (round_before e)) ->
    (∀ e : expr, expr_equivalent e (round_after e)) ->
    expr_refines (normalise_knowing round_before rounds before)
      (normalise_knowing round_after rounds after) ->
    expr_refines before after.

(* ======================================================================== *)
(* The second asking                                                        *)
(* ======================================================================== *)

(* [validate_unit] of the two terms normalised as above. The names that the
   round of the term before makes avoid the continuations of the units of
   the liftings and those given for the loops. *)
Definition validate_unit_knowing (rounds : nat) (unused : dropped)
    (slots : list value_slot) (G : loopified) (Ls : list lifting)
    (kept : list code_id) (before after : expr) : validation :=
  validate_unit rounds unused slots G Ls kept
    (normalise_knowing
       (normalise_before_round_avoiding
          (unit_continuations Ls ++ map snd G) kept)
       rounds before)
    (normalise_knowing (normalise_after_round kept) rounds after).

(* A pair that [validate_unit_knowing] validates is correct: the term after
   refines the term before, for the unit run on its own. *)
Definition validate_unit_knowing_sound_statement : Prop :=
  ∀ (rounds : nat) (unused : dropped) (slots : list value_slot)
    (G : loopified) (Ls : list lifting) (kept : list code_id)
    (before after : expr),
    validate_unit_knowing rounds unused slots G Ls kept before after
    <> Not_validated ->
    program_refines before after.

(* Under all environments, the term after refines the term before when the
   verdict is one of the two below. *)
Definition validate_unit_knowing_sound_everywhere_statement : Prop :=
  ∀ (rounds : nat) (unused : dropped) (slots : list value_slot)
    (G : loopified) (Ls : list lifting) (kept : list code_id)
    (before after : expr),
    (* CR-someday mshinwell: The verdicts [Same_once_unused_statics_removed],
       [Same_once_head_statics_removed] and [Same_once_lifted] are left out
       of this statement. *)
    validate_unit_knowing rounds unused slots G Ls kept before after
    = Same_up_to_bound_names
    ∨ validate_unit_knowing rounds unused slots G Ls kept before after
      = Same_once_normalised ->
    expr_refines before after.

(* The verdict is the same for a pair of terms and for the pair renamed,
   with the names given for the loops and the liftings renamed too, where
   the code of the term before is closed. *)
Definition validate_unit_knowing_equivariant_statement : Prop :=
  ∀ (r : renaming) (rounds : nat) (unused : dropped)
    (slots : list value_slot) (G : loopified) (Ls : list lifting)
    (kept : list code_id) (before after : expr),
    (* CR-someday mshinwell: [code_closed before] leaves out a term before
       whose code is open. *)
    code_closed before = true ->
    validate_unit_knowing rounds unused slots (rename_loopified r G)
      (map (rename_lifting r) Ls) kept (rename_expr r before)
      (rename_expr r after)
    = validate_unit_knowing rounds unused slots G Ls kept before after.

(* ======================================================================== *)
(* Renaming and scope                                                       *)
(* ======================================================================== *)

(* With a round that keeps scope, [normalise_knowing] keeps scope. *)
Definition normalise_knowing_keeps_scope_statement : Prop :=
  ∀ (round : expr -> expr) (rounds : nat),
    keeps_scope round -> keeps_scope (normalise_knowing round rounds).

(* With a round that commutes with renaming, [normalise_knowing] commutes
   with renaming. *)
Definition normalise_knowing_equivariant_statement : Prop :=
  ∀ (round : expr -> expr) (rounds : nat),
    rewrite_equivariant round ->
    rewrite_equivariant (normalise_knowing round rounds).

(* With a round that keeps scope and commutes with renaming up to the
   names that it makes, [normalise_knowing] commutes with renaming up to the
   names that it makes. *)
Definition normalise_knowing_equivariant_up_to_statement : Prop :=
  ∀ (round : expr -> expr) (rounds : nat),
    keeps_scope round ->
    equivariant_up_to round ->
    equivariant_up_to (normalise_knowing round rounds).

(* The same for a round given continuations that its names avoid, the same
   at every round ([equivariant_up_to_avoiding]: the two renamings agree on
   those continuations), with a round that keeps scope for every list. *)
Definition normalise_knowing_equivariant_up_to_avoiding_statement : Prop :=
  ∀ (round : list continuation -> expr -> expr) (rounds : nat),
    (∀ avoid : list continuation, keeps_scope (round avoid)) ->
    equivariant_up_to_avoiding round ->
    equivariant_up_to_avoiding
      (fun avoid => normalise_knowing (round avoid) rounds).
