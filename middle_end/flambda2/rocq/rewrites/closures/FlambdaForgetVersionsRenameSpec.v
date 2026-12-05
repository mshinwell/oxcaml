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

(* FlambdaForgetVersionsSpec.forget_versions commutes with renaming and
   keeps scope.

   This file is to be reviewed: the two statements. It has no
   definition.

   [forget_versions] makes every piece of code of a term state no older
   version (FlambdaModel.cm_newer_version_of), and leaves every other
   part of the term as it is. The older version that code states is a
   code id. A renaming (FlambdaNominalSpec.renaming) acts on variables
   and on continuations, and moves no code id. The rewrite leaves every
   binder and every occurrence of a variable or of a continuation as it
   is. So:
   - the rewrite of a renamed term is the rewrite of the term, renamed,
     by an equation, for every renaming and every term
     ([forget_versions_equivariant_statement]);
   - the rewrite keeps scope
     (FlambdaValidatorEquivarianceSpec.keeps_scope): on a term whose
     code is closed, the code of the result is closed, and a variable
     or a continuation that is free in the result is free in the term.
     Symbols and code ids are not counted.
   The proofs are in FlambdaForgetVersionsRenameProofs.v. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaNominalSpec
  FlambdaValidatorEquivarianceSpec FlambdaForgetVersionsSpec.
Import ListNotations.

Definition forget_versions_equivariant_statement : Prop :=
  rewrite_equivariant forget_versions.

Definition forget_versions_keeps_scope_statement : Prop :=
  keeps_scope forget_versions.
