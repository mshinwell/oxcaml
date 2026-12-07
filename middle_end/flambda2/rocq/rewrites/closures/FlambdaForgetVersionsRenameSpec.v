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

(* [forget_versions] commutes with renaming and keeps scope.

   [forget_versions] (FlambdaForgetVersionsSpec.v) makes every piece of
   code of a term state no older version ([cm_newer_version_of],
   FlambdaCodeMetadata.v), and leaves the rest of the term as it is. The older
   version is a code id, and a renaming moves no code id. So the rewrite
   of a renamed term is the rewrite of the term, renamed
   ([forget_versions_equivariant_statement]), and the rewrite keeps scope
   ([forget_versions_keeps_scope_statement]). The README.md of
   middle_end/flambda2/rocq/ explains the terms renaming, commutes with
   renaming and keeps scope.

   The proofs are in FlambdaForgetVersionsRenameProofs.v. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaNominalSpec
  FlambdaValidatorEquivarianceSpec FlambdaForgetVersionsSpec.
Import ListNotations.

Definition forget_versions_equivariant_statement : Prop :=
  rewrite_equivariant forget_versions.

Definition forget_versions_keeps_scope_statement : Prop :=
  keeps_scope forget_versions.
