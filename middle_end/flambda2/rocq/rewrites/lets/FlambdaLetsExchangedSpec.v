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

(* Two [Let]s next to each other may be exchanged, modulo a renaming of
   locations.

   This file is to be reviewed: the statements.

   The rule is of two [Let]s that bind different variables, of which
   neither defining expression uses the variable of the other, and of
   which each defining expression has at most generative effects: it
   writes to no cell that exists, and may make a new one
   (FlambdaHeapLawsSpec.named_at_most_generative_effects, the test of
   Simplify before it removes a [Let]). Two allocations of which
   neither uses the variable of the other are such [Let]s. The body is
   any term. The term with the two in one order and the term with the
   two in the other order are equivalent modulo a renaming of locations
   (FlambdaRefinesModuloRenamingSpec.v), from every state whose heap
   binds every location that the state holds: where both allocate, the
   two new cells have exchanged their locations. In this order:
   - the rule, for two expressions;
   - the rule in every context (FlambdaContextSpec.plug);
   - two such [Let]s for which FlambdaSemanticsSpec.expr_refines does
     not hold: the rule needs the comparison modulo a renaming;
   - two [Let]s of which the first uses the variable of the second, for
     which the rule does not hold.

   The proofs are in FlambdaLetsExchangedProofs.v. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlOption OxCamlList.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaValueSpec
  FlambdaSemanticsSpec FlambdaHeapSpec FlambdaHeapLawsSpec FlambdaNominalSpec
  FlambdaContextSpec FlambdaRefinesModuloRenamingSpec.
Import ListNotations.

(* Take two variables [x] and [y] that are different, and two defining
   expressions that have at most generative effects, such that [x] is
   not free in the defining expression of [y] and [y] is not free in
   the defining expression of [x] (FlambdaNominalSpec.var_free_in_named).
   Then the term that binds [x] and then [y] and the term that binds
   [y] and then [x], with the same body, are equivalent modulo a
   renaming of locations. The two terms are run from the same
   environments, static environment, heap and read record, where the
   heap binds every location that the state holds. One of the two goes
   wrong exactly when the other does, and one diverges exactly when the
   other does. Where either exits, the other exits by the same
   continuation, and one permutation of locations carries the values of
   the first exit onto those of the second and every cell that a lookup
   of the first heap returns onto the cell of the second heap. The
   static environments and the read records of the two exits are not
   compared. *)
Definition lets_exchanged_statement : Prop :=
  ∀ (x : variable) (kind_x : flambda_kind) (defining_x : named)
    (y : variable) (kind_y : flambda_kind) (defining_y : named)
    (body : expr),
    x <> y ->
    named_at_most_generative_effects defining_x = true ->
    named_at_most_generative_effects defining_y = true ->
    ~ var_free_in_named x defining_y ->
    ~ var_free_in_named y defining_x ->
    expr_equivalent_modulo_renaming
      (Let x kind_x defining_x (Let y kind_y defining_y body))
      (Let y kind_y defining_y (Let x kind_x defining_x body)).

(* The rule holds in every context. Take two [Let]s under the premises
   of the rule: different variables, defining expressions with at most
   generative effects, and neither defining expression uses the
   variable of the other. Then the context with the two in one order in
   its hole and the same context with the two in the other order, with
   the same body, are equivalent modulo a renaming of locations, from
   every state whose heap binds every location that the state holds.
   No premise about static bindings is needed: the two terms have the
   same body, so they agree on FlambdaEvalSpec.binds_statics. *)
Definition lets_exchanged_in_context_statement : Prop :=
  ∀ (c : context) (x : variable) (kind_x : flambda_kind) (defining_x : named)
    (y : variable) (kind_y : flambda_kind) (defining_y : named)
    (body : expr),
    x <> y ->
    named_at_most_generative_effects defining_x = true ->
    named_at_most_generative_effects defining_y = true ->
    ~ var_free_in_named x defining_y ->
    ~ var_free_in_named y defining_x ->
    expr_equivalent_modulo_renaming
      (plug c (Let x kind_x defining_x (Let y kind_y defining_y body)))
      (plug c (Let y kind_y defining_y (Let x kind_x defining_x body))).

(* The rule needs the comparison modulo a renaming. There are two
   [Let]s under the premises of the rule such that the term with the
   two exchanged does not refine the term in the sense of
   FlambdaSemanticsSpec.expr_refines, which asks for the same values
   and the same heap at an exit. In the proof the two [Let]s are the
   two allocations of FlambdaRefinesModuloRenamingSpec.two_blocks, run
   from the empty state: both terms exit with the locations of the
   block of tag 0 and of the block of tag 1, and the two blocks have
   exchanged their locations. *)
Definition lets_exchanged_not_refines_statement : Prop :=
  ∃ (x : variable) (kind_x : flambda_kind) (defining_x : named)
    (y : variable) (kind_y : flambda_kind) (defining_y : named)
    (body : expr),
    x <> y
    ∧ named_at_most_generative_effects defining_x = true
    ∧ named_at_most_generative_effects defining_y = true
    ∧ ~ var_free_in_named x defining_y
    ∧ ~ var_free_in_named y defining_x
    ∧ ~ expr_refines
          (Let x kind_x defining_x (Let y kind_y defining_y body))
          (Let y kind_y defining_y (Let x kind_x defining_x body)).

(* The premise that [y] is not free in the defining expression of [x]
   is needed. There are two [Let]s that have every other premise of the
   rule, such that the term with the two exchanged does not refine the
   term modulo a renaming of locations. In the proof the defining
   expression of [x] allocates a block whose one field is [y], the
   defining expression of [y] allocates an empty block, and the body
   exits with [x]. The start binds [y] to a constant. In the term the
   field is the [y] of the start, so the block holds the constant. In
   the term with the two exchanged the field is the new [y], so the
   block holds a location. No permutation of locations turns a
   constant into a location. *)
Definition lets_exchanged_needs_unused_statement : Prop :=
  ∃ (x : variable) (kind_x : flambda_kind) (defining_x : named)
    (y : variable) (kind_y : flambda_kind) (defining_y : named)
    (body : expr),
    x <> y
    ∧ named_at_most_generative_effects defining_x = true
    ∧ named_at_most_generative_effects defining_y = true
    ∧ ~ var_free_in_named x defining_y
    ∧ ~ expr_refines_modulo_renaming
          (Let x kind_x defining_x (Let y kind_y defining_y body))
          (Let y kind_y defining_y (Let x kind_x defining_x body)).
