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


(* The proof of the statement of FlambdaModelIntArithTheseTypedSpec.v.
   Nothing here needs review but that the theorem has the statement of
   its name. This file names the model only, and it moves to the model
   with its Spec file. Nothing is assumed. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList OxCamlOption.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaContainerTypesSpec FlambdaValueSpec FlambdaPrimitive
  FlambdaPrimitiveSpec FlambdaHeapSpec FlambdaSemanticsSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaTypeMeaningProofs FlambdaBindingTime
  FlambdaEnvAliases FlambdaEnvAliasesSpec FlambdaTypingEnv
  FlambdaTypingEnvSpec FlambdaTypingEnvInvariantSpec
  FlambdaTypingEnvExamplesSpec FlambdaTypingEnvRefinementSpec
  FlambdaProvers FlambdaProversSpec FlambdaSimplifyPrimitivesSpec
  FlambdaSimplifyArithSpec FlambdaSimplifyArithProofs
  FlambdaSimplifyPassSpec FlambdaSimplifyPassProofs.
From SimplifyAgainstModel Require Import
  FlambdaModelIntArithTheseTypedSpec.
Import ListNotations.

Local Open Scope Z_scope.

Theorem int_arith_tagged_these_typed : int_arith_tagged_these_typed_statement.
Proof.
  intros tenv op arg1 arg2 ty1 ty2 results Hty1 Hty2 Hwf1 Hwf2 Hresults
    arith.
  (* The statement is the third branch of [outcome_sound]. *)
  change
    (outcome_sound tenv arith
       (Stays_with_type (these_tagged_immediates results))).
  apply stays_with_type_pure; [ reflexivity | ].
  intros statics vars v Hsat Hnamed.
  destruct (int_arith_tagged_possible tenv statics vars op arg1 arg2 ty1
              ty2 v Hsat Hty1 Hty2 Hwf1 Hwf2 Hnamed)
    as [i1 [i2 [r [Hi1 [Hi2 [_ [_ [Heval ->]]]]]]]].
  apply these_tagged_immediates_satisfied. exists r.
  split; [ reflexivity | exact (Hresults i1 i2 r Hi1 Hi2 Heval) ].
Qed.
