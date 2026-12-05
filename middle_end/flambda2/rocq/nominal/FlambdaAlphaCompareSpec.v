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


(* The comparisons of two terms give the same answer when a term is
   replaced by a term that is the same up to bound names.

   This file is to be reviewed: the statements.

   Two terms are the same up to bound names when
   FlambdaAlphaSpec.alpha_equivalent relates them. Three tests of the
   model take two terms and answer [true] or [false]:
   - FlambdaCompareSpec.expr_eqb, the comparison of two terms up to
     their bound names, with no names paired at the start;
   - FlambdaCompareOrderSpec.expr_says_at_least, the same comparison
     in which the first term may state more of its parameters and of
     the results of its code than the second;
   - FlambdaGuardScopeSpec.scope_kept, which asks that the code of the
     second term is closed and that its free names are among those of
     the first.
   Each has two statements: its answer is the same where the first
   term is replaced by a variant ([..._from_variant]), and where the
   second term is ([..._from_target_variant]). No statement asks that
   code is closed or that binders are distinct. [expr_eqb] accepts
   every two terms that are the same up to bound names, and other
   pairs too (FlambdaCompareAlphaSpec.alpha_equivalent_accepted_statement
   and expr_eqb_repeated_parameter_statement); the statements do not
   need that it accepts no other pair.
   The proofs are in FlambdaAlphaCompareProofs.v. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaSemanticsSpec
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

(* [scope_kept e e'] reads of [e] its free variables and its free
   continuations, as lists of which it asks only what is in them. Two
   terms that are the same up to bound names have the same free names.
   Where [e] and [variant] are the same up to bound names, the test
   answers the same of [e] and [e'] as of [variant] and [e']. *)
Definition scope_kept_from_variant_statement : Prop :=
  ∀ e variant e' : expr,
    alpha_equivalent e variant ->
    scope_kept e e' = scope_kept variant e'.

(* [scope_kept e e'] reads of [e'] its free names so, and whether its
   code is closed. Two terms that are the same up to bound names have
   their code closed together. Where [e'] and [variant] are the same up
   to bound names, the test answers the same of [e] and [e'] as of [e]
   and [variant]. *)
Definition scope_kept_from_target_variant_statement : Prop :=
  ∀ e e' variant : expr,
    alpha_equivalent e' variant ->
    scope_kept e e' = scope_kept e variant.
