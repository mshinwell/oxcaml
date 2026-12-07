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

(* Three tests on pairs of terms respect alpha-equivalence in each argument.

   The README.md of middle_end/flambda2/rocq/ explains alpha-equivalence and
   closed code. The three tests answer [true] or [false]:
   - [expr_eqb], the comparison of two terms up to their bound names, here
     with no names paired at the start;
   - [expr_says_at_least], the same comparison, except that the first term
     may state more of its parameters and of the results of its code than
     the second;
   - [scope_kept], which asks that the code of the second term is closed and
     that its free names are among those of the first.
   Names ending in _from_variant_statement refer to replacement of the first
   term. Names ending in _from_target_variant_statement refer to replacement
   of the second.
   The proofs are in FlambdaAlphaCompareProofs.v. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaSemanticsSpec
  FlambdaNominalSpec FlambdaAlphaSpec FlambdaCompareSpec
  FlambdaCompareOrderSpec FlambdaGuardScopeSpec.
Import ListNotations.

(* ======================================================================== *)
(* The comparison up to bound names                                         *)
(* ======================================================================== *)

(* Where [e] and [variant] are the same up to bound names, the
   comparison answers the same of [e] and [e'] as of [variant] and
   [e']. *)
Definition expr_eqb_from_variant_statement : Prop :=
  ∀ e variant e' : expr,
    alpha_equivalent e variant ->
    expr_eqb [] [] e e' = expr_eqb [] [] variant e'.

(* Where [e'] and [variant] are the same up to bound names, the
   comparison answers the same of [e] and [e'] as of [e] and
   [variant]. *)
Definition expr_eqb_from_target_variant_statement : Prop :=
  ∀ e e' variant : expr,
    alpha_equivalent e' variant ->
    expr_eqb [] [] e e' = expr_eqb [] [] e variant.

(* ======================================================================== *)
(* The comparison in which the first term may state more                    *)
(* ======================================================================== *)

(* Where [e] and [variant] are the same up to bound names, the
   comparison answers the same of [e] and [e'] as of [variant] and
   [e']. *)
Definition expr_says_at_least_from_variant_statement : Prop :=
  ∀ e variant e' : expr,
    alpha_equivalent e variant ->
    expr_says_at_least [] [] e e' = expr_says_at_least [] [] variant e'.

(* Where [e'] and [variant] are the same up to bound names, the
   comparison answers the same of [e] and [e'] as of [e] and
   [variant]. *)
Definition expr_says_at_least_from_target_variant_statement : Prop :=
  ∀ e e' variant : expr,
    alpha_equivalent e' variant ->
    expr_says_at_least [] [] e e' = expr_says_at_least [] [] e variant.

(* ======================================================================== *)
(* The test of scope                                                        *)
(* ======================================================================== *)

(* Replacing [e] by an alpha-equivalent term leaves [scope_kept e e']
   unchanged: the test needs only the free variables and free continuations
   of [e], and the replacement has the same ones. *)
Definition scope_kept_from_variant_statement : Prop :=
  ∀ e variant e' : expr,
    alpha_equivalent e variant ->
    scope_kept e e' = scope_kept variant e'.

(* Replacing [e'] by an alpha-equivalent term leaves [scope_kept e e']
   unchanged: both terms have the same free variables and free continuations,
   and one has closed code if and only if the other does. *)
Definition scope_kept_from_target_variant_statement : Prop :=
  ∀ e e' variant : expr,
    alpha_equivalent e' variant ->
    scope_kept e e' = scope_kept e variant.
