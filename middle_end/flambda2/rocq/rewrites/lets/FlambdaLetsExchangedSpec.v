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

(* Adjacent [Let]s may be exchanged modulo a renaming of locations.

   The rule is of two [Let]s that bind different variables, of which each
   defining expression has at most generative effects: it writes to no cell
   that exists, and may make a new one ([named_at_most_generative_effects],
   FlambdaHeapLawsSpec.v, the test of Simplify before it removes a [Let]).
   Neither defining expression uses the variable of the other. The two
   orders are equivalent modulo a renaming of locations
   ([expr_equivalent_modulo_renaming], FlambdaRefinesModuloRenamingSpec.v),
   from every state whose heap binds every location that the state holds:
   where each [Let] allocates a heap cell, the two cells exchange locations.
   The file states the rule and the rule in every context. It also states
   that the exchanged term need not refine the term under [expr_refines],
   and that the rule needs the variable of the second [Let] not to be free
   in the defining expression of the first. The proofs are in
   FlambdaLetsExchangedProofs.v. The README.md of middle_end/flambda2/rocq/
   explains refinement. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlOption OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaValueSpec
  FlambdaSemanticsSpec FlambdaHeapSpec FlambdaHeapLawsSpec FlambdaNominalSpec
  FlambdaContextSpec FlambdaRefinesModuloRenamingSpec.
Import ListNotations.

(* The rule: the term that binds [x] and then [y] and the term that binds
   [y] and then [x], with the same body, are equivalent modulo a renaming of
   locations ([var_free_in_named] is in FlambdaFreeNamesRelationsSpec.v). *)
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

(* The rule holds in every context ([plug], FlambdaContextSpec.v). *)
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

(* The exchanged term need not refine the term under [expr_refines], which
   asks for the same values and heap at an exit: the blocks of [two_blocks]
   (FlambdaRefinesModuloRenamingSpec.v) exchange locations. *)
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

(* The premise that [y] is not free in the defining expression of [x] is
   needed: in the witness, the block that [x] is bound to holds a constant in
   one order and a location in the other. *)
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
