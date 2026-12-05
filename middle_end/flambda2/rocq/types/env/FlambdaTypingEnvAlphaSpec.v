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


(* The refinements relative to a typing environment are kept when a
   term is replaced by a term that is the same up to bound names.

   This file is to be reviewed: the statements.

   FlambdaTypingEnvRefinementSpec.expr_refines_under and
   expr_equivalent_under are FlambdaSemanticsSpec.expr_refines and
   expr_equivalent asked only under the environments that satisfy a
   typing environment strictly. That condition does not read the term.
   Two terms are the same up to bound names when
   FlambdaAlphaSpec.alpha_equivalent relates them, and such terms are
   equivalent under all environments
   (FlambdaAlphaSpec.alpha_equivalent_sound_statement). So each
   relation holds of a term where it holds of a variant of the term.
   The statements have the two forms of nominal/FlambdaAlphaRefinesSpec.v:
   [..._from_variant] replaces the first term and [..._from_target_variant] the
   second. Nothing is asked of the typing environment: a variant may
   bind a variable that the typing environment names.
   The proofs are in FlambdaTypingEnvAlphaProofs.v. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaSemanticsSpec
  FlambdaNominalSpec FlambdaAlphaSpec.
From OxCamlFlambda2Types Require Import FlambdaTypingEnv
  FlambdaTypingEnvRefinementSpec.
Import ListNotations.

(* Where [source] and [variant] are the same up to bound names and
   [target] refines [variant] under the typing environment [tenv],
   [target] refines [source] under [tenv]. *)
Definition expr_refines_under_from_variant_statement : Prop :=
  ∀ (tenv : Typing_env.t) (source variant target : expr),
    alpha_equivalent source variant ->
    expr_refines_under tenv variant target ->
    expr_refines_under tenv source target.

(* Where [target] and [variant] are the same up to bound names and
   [variant] refines [source] under [tenv], [target] refines [source]
   under [tenv]. *)
Definition expr_refines_under_from_target_variant_statement : Prop :=
  ∀ (tenv : Typing_env.t) (source target variant : expr),
    alpha_equivalent target variant ->
    expr_refines_under tenv source variant ->
    expr_refines_under tenv source target.

(* Where [e] and [variant] are the same up to bound names and [variant]
   and [e'] are equivalent under [tenv], [e] and [e'] are equivalent
   under [tenv]. *)
Definition expr_equivalent_under_from_variant_statement : Prop :=
  ∀ (tenv : Typing_env.t) (e variant e' : expr),
    alpha_equivalent e variant ->
    expr_equivalent_under tenv variant e' ->
    expr_equivalent_under tenv e e'.

(* Where [e'] and [variant] are the same up to bound names and [e] and
   [variant] are equivalent under [tenv], [e] and [e'] are equivalent
   under [tenv]. *)
Definition expr_equivalent_under_from_target_variant_statement : Prop :=
  ∀ (tenv : Typing_env.t) (e e' variant : expr),
    alpha_equivalent e' variant ->
    expr_equivalent_under tenv e variant ->
    expr_equivalent_under tenv e e'.
