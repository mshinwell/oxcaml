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

(* FlambdaExpandSetsSpec.expand_sets commutes with renaming and keeps scope.

   This file is to be reviewed: the two statements. The proofs are in
   FlambdaExpandSetsNamesProofs.v, which needs no review. The README.md of
   middle_end/flambda2/rocq/ explains the terms "commutes with renaming"
   and "keeps scope".

   The rewrite makes no name. It does not go into code that is bound in the
   body of code. At each [Let_set_of_closures] that it comes to, it expands
   the binding if its variables are distinct and there are as many
   variables as functions, at least one. The expansion is the term of
   FlambdaClosureTermsSpec.let_closures, which binds each variable by a
   [Let] and projects the other closures from the first. A renaming changes
   none of these conditions, nor where a binding is
   ([expand_sets_equivariant_statement]). The value slots of the binding
   are in the first [Let], outside the scope of the variable that it binds
   ([expand_sets_keeps_scope_statement]).

   No validation applies [expand_sets]: a tool applies it to the two terms
   that it is given before it asks for a verdict. The statements that a
   verdict is unchanged by renaming, such as
   FlambdaValidatorEquivarianceSpec.validate_unit_renamed_alike_statement,
   ask that the code of the term before is closed. The two statements here
   are what is needed to apply those statements of the verdict to the terms
   that the tool is given. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaNominalSpec
  FlambdaValidatorEquivarianceSpec FlambdaExpandSetsSpec.
Import ListNotations.

Definition expand_sets_equivariant_statement : Prop :=
  rewrite_equivariant expand_sets.

(* CR-someday mshinwell: [expand_sets_keeps_scope_statement] and
   [expand_sets_equivariant_statement] are separate from the statements of the
   verdict. No statement here gives their combined result for terms renamed
   before expansion. *)
Definition expand_sets_keeps_scope_statement : Prop :=
  keeps_scope expand_sets.
