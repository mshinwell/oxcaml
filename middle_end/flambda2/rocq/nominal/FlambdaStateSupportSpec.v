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

(* Every state has a finite support: with the action of
   FlambdaEquivarianceSpec.v, the states of the machine are a nominal
   set.

   This file is to be reviewed: the two statements. A nominal set is a
   set with an action of the permutations of names in which every
   element has a finite support: finitely many names such that a
   permutation which fixes them fixes the element.
   - [state_finitely_supported_statement]: there are finitely many
     variables and continuations such that a renaming which fixes them
     leaves the state as it is. The equality is [=], so they are the
     names that occur in the state, those that it binds among them;
   - [stack_configuration_finitely_supported_statement]: the same of a
     state with a stack of exception handlers and of calls, which the
     machine of FlambdaTrapSpec.v runs.
   The same of an expression is
   FlambdaFiniteSupportExprSpec.expr_finitely_supported_statement, in a
   file that this one exports. A state is not made an instance of
   FlambdaNameAbstractionSpec.contains_names: that interface is for one
   sort of name at a time, and it asks for the free names, which with
   [=] are all the names that occur. The proofs are in
   FlambdaStateSupportProofs.v, which needs no review. The README.md of
   middle_end/flambda2/rocq/ explains the terms machine, state and
   renaming. *)

From Stdlib Require Import ZArith List.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaContainerTypesSpec
  FlambdaSemanticsSpec FlambdaNominalSpec FlambdaNameAbstractionSpec
  FlambdaEquivarianceSpec FlambdaTrapSpec.
Import ListNotations.
From OxCamlFlambda2 Require Export FlambdaFiniteSupportExprSpec.

Definition state_finitely_supported_statement : Prop :=
  ∀ s : state,
    ∃ (vs : list variable) (ks : list continuation),
      ∀ r : renaming,
        fixes (variable_permutation r) vs ->
        fixes (continuation_permutation r) ks ->
        rename_state r s = s.

(* A state and a stack, which are what the machine of FlambdaTrapSpec.v
   runs, are supported together by finitely many names. *)
Definition stack_configuration_finitely_supported_statement : Prop :=
  ∀ (s : state) (st : stack),
    ∃ (vs : list variable) (ks : list continuation),
      ∀ r : renaming,
        fixes (variable_permutation r) vs ->
        fixes (continuation_permutation r) ks ->
        rename_state r s = s ∧ rename_stack r st = st.
