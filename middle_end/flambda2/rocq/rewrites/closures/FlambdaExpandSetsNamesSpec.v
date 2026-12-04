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

(* FlambdaExpandSetsSpec.expand_sets commutes with renaming and keeps
   scope.

   This file is to be reviewed: the two statements. The proofs are in
   FlambdaExpandSetsNamesProofs.v, which needs no review.

   The rewrite makes no name. The term that FlambdaClosureTermsSpec.let_closures
   gives binds the variables of the [Let_set_of_closures], each by a
   [Let], and names the first of them where it projects the others; it
   names no other variable and no continuation. The rewrite does not
   come to every binding: it does not go into code that is bound in
   the body of code (FlambdaExpandSetsSpec.v). Whether it expands a
   binding that it comes to depends on how many variables and how
   many functions the binding has and on whether its variables are
   distinct. A renaming changes none of the three, nor where a
   binding is in the term. So the rewrite of a renamed term is the
   rewrite of the term, renamed
   ([expand_sets_equivariant_statement]).

   "Keeps scope" is FlambdaValidatorEquivarianceSpec.keeps_scope: on a
   term whose code is closed, the code of the result is closed, and a
   variable or a continuation that is free in the result is free in
   the term. Symbols and code ids are not counted. The value slots of
   the binding are outside the scope of its variables, and in the term
   of [let_closures] they are in the first [Let], outside the scope of
   the variable that it binds; the projections name that variable
   only.

   What the two are for. No validator applies [expand_sets]: a tool
   applies it to the two terms that it is given before it asks a
   validator. The statements that a verdict is the same of a pair of
   terms and of the pair renamed
   (FlambdaValidatorEquivarianceSpec.validate_unit_renamed_alike_statement
   and those like it) are of the terms that the validator is given,
   and ask that the code of the term before is closed. By the first
   statement here the expansion of a renamed term is the expansion of
   the term, renamed, and by the second the code of the expansion is
   closed where the code of the term is. No statement puts the three
   together. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaNominalSpec
  FlambdaValidatorEquivarianceSpec FlambdaExpandSetsSpec.
Import ListNotations.

Definition expand_sets_equivariant_statement : Prop :=
  rewrite_equivariant expand_sets.

Definition expand_sets_keeps_scope_statement : Prop :=
  keeps_scope expand_sets.
