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

(* Following aliases from nothing known keeps scope.

   This file is to be reviewed: the statement.

   The statement says that the [follow_aliases] of
   FlambdaEnvAliasesFollowSpec.v, started from nothing known
   ([Known.empty]), keeps scope; the README.md of
   middle_end/flambda2/rocq/ explains that term. The validation runs the
   [follow_aliases] of FlambdaAliasesSpec.v, of which
   FlambdaKeepsScopeSpec.v states that it keeps scope. The rewrite of
   FlambdaEnvAliasesFollowSpec.v is written to run in the place of that
   one, and the validation then needs this statement.

   It holds because, at each subterm, every variable in what is known is
   free in the whole term or bound around the subterm. When a variable
   is bound again, [Known.bind] first forgets what was known of it. The
   code that a [Let_static] binds is left as it is, and no continuation
   is touched.
   The proof, in FlambdaEnvAliasesFollowScopeProofs.v, follows the one of
   FlambdaKeepsScopeProofs.v. *)

From Stdlib Require Import ZArith List.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage
  FlambdaValidatorEquivarianceSpec.
From OxCamlFlambda2Types Require Import FlambdaEnvAliasesFollowSpec.
Import ListNotations.

Definition follow_aliases_knowing_nothing_keeps_scope_statement : Prop :=
  keeps_scope (FlambdaEnvAliasesFollowSpec.follow_aliases Known.empty).
