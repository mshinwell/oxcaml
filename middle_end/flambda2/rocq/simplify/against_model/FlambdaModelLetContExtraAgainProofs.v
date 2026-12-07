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

(* THE ORIGIN OF THIS FILE. The proofs of
   FlambdaModelLetContExtraAgainSpec.v, written for its statements.
   The proof of [handler_reads_same_again] is that of
   [handler_reads_same_new] of
   FlambdaModelLetContExtraMaskedProofs.v, a file of this folder,
   with one case more; like it, it applies by name two lemmas of
   FlambdaModelLetContExtraProofs.v on the variables that a list of
   parameters binds. No file of the compiler was read for this
   file. *)

(* The proofs of FlambdaModelLetContExtraAgainSpec.v. This file
   needs no review but that every theorem is of its statement and
   ends in Qed. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList OxCamlOption.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaContainerTypesSpec FlambdaContainerTypesProofs FlambdaValueSpec FlambdaHeapSpec
  FlambdaSemanticsSpec FlambdaSemanticsLawsProofs FlambdaExitWorldSpec
  FlambdaExitWorldProofs FlambdaBindersSpec FlambdaRunUnderSpec
  FlambdaRunUnderProofs FlambdaNominalSpec FlambdaUnusedParamsSpec
  FlambdaUnusedParamsProofs FlambdaWellFormedSpec FlambdaRangeSpec
  FlambdaRangeProofs.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaBindingTime FlambdaTypingEnv FlambdaTypingEnvSpec.
From SimplifyAgainstModel Require Import FlambdaModelParamsDroppedSpec
  FlambdaModelTagsSpec FlambdaModelExitsSpec FlambdaModelExitsProofs
  FlambdaModelLetContExtraSpec FlambdaModelLetContExtraProofs
  FlambdaModelLetContExtraMaskedSpec FlambdaModelLetContExtraAgainSpec.
Import ListNotations.

Theorem starts_same_values : starts_same_values_statement.
Proof.
  intros good tenv statics vars vars' valuation Hsame Hstart.
  destruct (proj1 (starts_parts _ _ _ _ _) Hstart)
    as (Hbound & Hsatisfied & Hagrees & Hgood).
  apply starts_parts.
  split; [ | split; [ exact Hsatisfied | split; [ | exact Hgood ] ] ].
  - intros y Hy. rewrite (Hsame y Hy). exact (Hbound y Hy).
  - intros y Hy. rewrite (Hsame y Hy). exact (Hagrees y Hy).
Qed.

Theorem starts_bound_again : starts_bound_again_statement.
Proof.
  intros good tenv statics vars valuation x v Hx.
  apply starts_same_values. intros y _. rewrite lookup_cons.
  destruct (Pos.eqb_spec y x) as [-> | _]; [ symmetry; exact Hx | ].
  reflexivity.
Qed.

Theorem handler_reads_same_again : handler_reads_same_again_statement.
Proof.
  intros extra extras handler handler_vars all_vars Hbind Hsame y Hy.
  destruct (in_dec Pos.eq_dec y extra) as [Hin | Hout];
    [ exact (Hsame y Hin Hy) | ].
  destruct (bind_params_pushed extra extras handler_vars all_vars Hbind)
    as [-> _].
  apply lookup_pushed_other. exact Hout.
Qed.
