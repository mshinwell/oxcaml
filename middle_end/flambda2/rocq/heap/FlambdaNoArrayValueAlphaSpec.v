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


(* The refinement from the states that are free of arrays is kept when
   a term is replaced by a term that is the same up to bound names.

   This file is to be reviewed: the statements.

   FlambdaNoArrayValueObserversSpec.expr_refines_free_of_arrays is
   FlambdaSemanticsSpec.expr_refines asked only from the states of the
   source that are free of arrays
   (FlambdaNoArrayValueSpec.state_free_of_arrays). That condition reads
   the term of the source: the primitive [Make_immutable_array] occurs
   nowhere in it, its handlers and the code that it binds included
   (FlambdaNoArrayValueSpec.makes_array). It does not exclude the
   primitive that makes a mutable array. Two terms are the same up to
   bound names when FlambdaAlphaSpec.alpha_equivalent relates them, and
   [makes_array] gives the same answer of two such terms. The other
   parts of the condition do not read the term. So the condition holds
   of a state exactly when it holds of the same state with a variant
   of its term. The two statements have the forms of
   FlambdaAlphaRefinesSpec.v.
   The proofs are in FlambdaNoArrayValueAlphaProofs.v. *)

From Stdlib Require Import List.
From OxCamlStdlib Require Import OxCamlLogic.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaSemanticsSpec
  FlambdaNominalSpec FlambdaAlphaSpec FlambdaNoArrayValueSpec
  FlambdaNoArrayValueObserversSpec.
Import ListNotations.

(* Where [source] and [variant] are the same up to bound names and
   [target] refines [variant] from the states of [variant] that are
   free of arrays, [target] refines [source] from the states of
   [source] that are free of arrays. *)
Definition expr_refines_free_of_arrays_from_variant_statement : Prop :=
  ∀ source variant target : expr,
    alpha_equivalent source variant ->
    expr_refines_free_of_arrays variant target ->
    expr_refines_free_of_arrays source target.

(* Where [target] and [variant] are the same up to bound names and
   [variant] refines [source] from the states of [source] that are free
   of arrays, [target] refines [source] from those states. *)
Definition expr_refines_free_of_arrays_from_target_variant_statement : Prop :=
  ∀ source target variant : expr,
    alpha_equivalent target variant ->
    expr_refines_free_of_arrays source variant ->
    expr_refines_free_of_arrays source target.
