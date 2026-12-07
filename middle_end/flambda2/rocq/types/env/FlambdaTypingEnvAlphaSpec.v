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


(* Refinement relative to a typing environment is kept up to bound names.

   [expr_refines_under] and [expr_equivalent_under] are [expr_refines] and
   [expr_equivalent] asked only under the environments that satisfy a
   typing environment strictly; FlambdaTypingEnvRefinementSpec.v defines
   them. Strict satisfaction ([env_satisfies_strictly]) does not depend on
   the term. Each relation holds of two terms wherever it holds with either
   term replaced by a variant of it: a term that is the same up to bound
   names. The README.md of middle_end/flambda2/rocq/ explains the terms
   refinement, equivalent, satisfies and up to bound names. The proofs are
   in FlambdaTypingEnvAlphaProofs.v. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaSemanticsSpec
  FlambdaNominalSpec FlambdaAlphaSpec.
From OxCamlFlambda2Types Require Import FlambdaTypingEnv
  FlambdaTypingEnvRefinementSpec.
Import ListNotations.

(* If [variant] is a variant of [source] and [target] refines [variant]
   under the typing environment [tenv], [target] refines [source] under
   [tenv]. *)
Definition expr_refines_under_from_variant_statement : Prop :=
  ∀ (tenv : Typing_env.t) (source variant target : expr),
    alpha_equivalent source variant ->
    expr_refines_under tenv variant target ->
    expr_refines_under tenv source target.

(* If [variant] is a variant of [target] and refines [source] under
   [tenv], [target] refines [source] under [tenv]. *)
Definition expr_refines_under_from_target_variant_statement : Prop :=
  ∀ (tenv : Typing_env.t) (source target variant : expr),
    alpha_equivalent target variant ->
    expr_refines_under tenv source variant ->
    expr_refines_under tenv source target.

(* If [variant] is a variant of [e] and is equivalent to [e'] under
   [tenv], [e] and [e'] are equivalent under [tenv]. *)
Definition expr_equivalent_under_from_variant_statement : Prop :=
  ∀ (tenv : Typing_env.t) (e variant e' : expr),
    alpha_equivalent e variant ->
    expr_equivalent_under tenv variant e' ->
    expr_equivalent_under tenv e e'.

(* If [variant] is a variant of [e'] and [e] is equivalent to it under
   [tenv], [e] and [e'] are equivalent under [tenv]. *)
Definition expr_equivalent_under_from_target_variant_statement : Prop :=
  ∀ (tenv : Typing_env.t) (e e' variant : expr),
    alpha_equivalent e' variant ->
    expr_equivalent_under tenv e variant ->
    expr_equivalent_under tenv e e'.
