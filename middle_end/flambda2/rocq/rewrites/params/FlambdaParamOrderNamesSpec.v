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

(* [order_params] commutes with renaming and keeps scope.

   This file is to be reviewed: the two statements. The proofs are in
   FlambdaParamOrderNamesProofs.v, which needs no review.

   The pass compares names only for equality and makes none. It orders
   used parameters by their first free occurrences in the handler body
   and leaves unused parameters last, in their original order. Renaming
   preserves those positions, so the pass chooses the same permutation.
   The result binds and mentions the same names as the term.

   The README.md of middle_end/flambda2/rocq/ explains the terms
   "commutes with renaming" and "keeps scope". [keeps_scope] has the
   premise that the code of the term is closed; the equivalence of
   FlambdaParamOrderSpec.v has no premise. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaNominalSpec
  FlambdaValidatorEquivarianceSpec FlambdaParamOrderSpec.
Import ListNotations.

Definition order_params_equivariant_statement : Prop :=
  rewrite_equivariant order_params.

Definition order_params_keeps_scope_statement : Prop :=
  keeps_scope order_params.
