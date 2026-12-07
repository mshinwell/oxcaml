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

(* The recovery of comparisons from three-way results keeps scope.

   This file is to be reviewed: the statement, against
   FlambdaValidatorEquivarianceSpec.keeps_scope and
   FlambdaRecoverComparisonSpec.recover_known_comparisons.

   The statement says that [recover_known_comparisons] keeps scope. The
   pass replaces a test of the result of a three-way comparison by a
   comparison of the arguments of a primitive that an enclosing [Let]
   binds. No binder between that [Let] and the test rebinds those
   arguments: what the pass knows of a variable is forgotten under a
   binder of that variable or of an argument of the primitive bound to
   it. The validator's proof about renaming uses this statement for the
   comparison pass.

   The statement has a file of its own because [keeps_scope] is defined
   after the validation, which applies the rewrite. The proof is in
   FlambdaRecoverComparisonScopeProofs.v. The README.md of
   middle_end/flambda2/rocq/ explains the term keeps scope. *)

From Stdlib Require Import ZArith List.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage
  FlambdaValidatorEquivarianceSpec FlambdaRecoverComparisonSpec.
Import ListNotations.

Definition recover_known_comparisons_keeps_scope_statement : Prop :=
  keeps_scope recover_known_comparisons.
