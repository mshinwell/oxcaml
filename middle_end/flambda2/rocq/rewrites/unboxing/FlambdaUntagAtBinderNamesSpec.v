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


(* The untagging pass [bind_untaggings] commutes with renaming and keeps scope.
   The pass is defined in FlambdaUntagAtBinderSpec.v.

   This file is to be reviewed: the two statements. The proofs are in
   FlambdaUntagAtBinderNamesProofs.v, which needs no review. The README.md
   of middle_end/flambda2/rocq/ explains the terms "commutes with renaming"
   and "keeps scope".

   Both statements are about the function alone, whatever the machine
   tests. The pass makes no name and compares names only by equality. When
   the pass finds an untagging of a handler parameter [x], it picks the
   first matching [Let] in a fixed walk; a renaming keeps that order and
   which [Let]s match. If the variable [u] of that [Let] is neither a parameter
   of the handler nor free in it, the pass binds [u] to the untagging of
   [x] at the head of the handler and removes the [Let]s of [u] to that
   untagging, stopping at any other binder of [u] or of [x]. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaNominalSpec
  FlambdaValidatorEquivarianceSpec FlambdaUntagAtBinderSpec.
Import ListNotations.

Definition bind_untaggings_equivariant_statement : Prop :=
  rewrite_equivariant bind_untaggings.

Definition bind_untaggings_keeps_scope_statement : Prop :=
  keeps_scope bind_untaggings.
