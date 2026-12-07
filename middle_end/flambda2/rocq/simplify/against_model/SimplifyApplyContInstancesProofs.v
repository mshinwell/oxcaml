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


(* A WITNESS, NOT A RESULT ABOUT SIMPLIFY: the proofs of the closed
   instance of SimplifyApplyContInstancesSpec.v. Nothing is assumed in
   this file. *)

From Stdlib Require Import ZArith List.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaValueSpec FlambdaSemanticsSpec FlambdaContainerTypesSpec FlambdaNominalSpec
  FlambdaUnusedParamsSpec.
From OxCamlFlambda2Types Require Import FlambdaTypingEnv FlambdaTypingEnvSpec
  FlambdaEnvAliasesSpec FlambdaEnvAliasesProofs.
From SimplifyAgainstModel Require Import FlambdaModelExitsSpec
  FlambdaModelExitsProofs SimplifyExprInlineReadingsSpec
  SimplifyApplyContInstancesSpec.
Import ListNotations.

(* The empty typing environment is satisfied strictly by every state. *)
Lemma create_satisfied_strictly (statics : static_env) (vars : env) :
  env_satisfies_strictly Typing_env.create statics vars.
Proof.
  split.
  - intros x Hx. unfold in_scope_in_terms in Hx. vm_compute in Hx.
    discriminate Hx.
  - exists vars. split.
    + split; [reflexivity | split].
      * intros n ty bt v Hl. vm_compute in Hl. discriminate Hl.
      * apply empty_respected.
    + intros x Hx. unfold in_scope_in_terms in Hx. vm_compute in Hx.
      discriminate Hx.
Qed.

Theorem inline_instance : inline_instance_statement.
Proof.
  intros good tenv. cbv zeta.
  split; [reflexivity | ].
  split; [reflexivity | ].
  split.
  { intros x Hin Hfree. cbn in Hin, Hfree. inversion Hfree as [y l Hy | y l Hy];
      subst; [exact Hy | inversion Hy]. }
  split.
  { intros statics vars valuation vs handler_vars _ _ _ _ _ _.
    apply (proj2 (starts_always Typing_env.create statics handler_vars)).
    apply create_satisfied_strictly. }
  split; [apply answers_same_stable | ].
  apply apply_cont_rebuilt_same. intros vars w o _. reflexivity.
Qed.
