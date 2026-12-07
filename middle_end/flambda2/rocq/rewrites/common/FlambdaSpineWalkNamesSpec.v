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

(* This file states when [walk_spine] commutes with renaming and keeps scope.

   At each node of the spine, [walk_spine] (FlambdaSpineWalkSpec.v)
   applies the rewrite after visiting that node's children on the spine.
   The spine goes into the bodies of bindings and into the handlers of
   non-recursive continuations, but not into code nor into the handlers of
   recursive continuations.

   The two statements say that the walk commutes with renaming whenever the
   rewrite of one node does, and that it keeps scope whenever the rewrite of
   one node does. The README.md of middle_end/flambda2/rocq/ explains the
   terms commutes with renaming and keeps scope.

   This file is to be reviewed: the two statements. The proofs are in
   FlambdaSpineWalkNamesProofs.v, which needs no review. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaNominalSpec
  FlambdaValidatorEquivarianceSpec FlambdaSpineWalkSpec.
Import ListNotations.

Definition walk_spine_equivariant_statement : Prop :=
  ∀ step : expr -> expr,
    rewrite_equivariant step -> rewrite_equivariant (walk_spine step).

Definition walk_spine_keeps_scope_statement : Prop :=
  ∀ step : expr -> expr, keeps_scope step -> keeps_scope (walk_spine step).
