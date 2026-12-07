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

(* Names in the terms of Flambda 2: the files of the theory, in the
   order in which they are read.

   This file has no declaration. It exports the five files below, so
   that a file which loads it has all of them:
   - FlambdaPermutationSpec.v: the permutations of names with finite
     support, as lists of swaps;
   - FlambdaRenamingSpec.v: a renaming, one permutation of variables and
     one of continuations;
   - FlambdaFiniteSupportExprSpec.v: the action of a renaming on terms
     ([rename_expr]), and what it does to the free names of a term;
   - FlambdaFreeNamesRelationsSpec.v: the relations "is free in", which
     do not go into code;
   - FlambdaUnusedBindingsSpec.v: a binding that is not used may be
     removed.

   The compiler treats a binder as a name abstraction: a term stands for
   its class up to bound names. The terms of FlambdaTermLanguage.v are
   expressions with named binders that shadow, and these files are the
   part of the theory of nominal sets that the compiler uses, with
   [expr_equivalent] in the place of equality of classes. What a binder
   is, as a name abstraction, is FlambdaCanonicalFreeNamesSpec.v; the
   general notions are FlambdaNameAbstractionSpec.v; alpha-equivalence
   is FlambdaAlphaSpec.v; the equivariance of the machine is
   FlambdaEquivarianceSpec.v. The README.md of middle_end/flambda2/rocq/
   explains the terms machine, renaming, up to bound names and
   alpha-equivalent. *)

From OxCamlFlambda2 Require Export FlambdaPermutationSpec FlambdaRenamingSpec
  FlambdaFiniteSupportExprSpec FlambdaFreeNamesRelationsSpec
  FlambdaUnusedBindingsSpec.
