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


(* THE NINE PREMISES OF THE MODEL ALONE AT A SECOND VARIABLE: the lemma
   [toy_model_premises] of BindingToyModel.v, stated and proved again
   at the variable [x2] of the model, the variable that the maker of a
   variable of the toy (SimplifyBindingJointExample.v) makes from the
   first start. The proof is that of BindingToyModel.v with [x2] for
   [x0]. A CLOSED EXAMPLE, NOT A RESULT ABOUT THE COMPILER.

   This file follows no file of the compiler. *)

From Stdlib Require Import ZArith Bool List Arith.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaContainerTypesSpec FlambdaValueSpec FlambdaHeapSpec FlambdaSemanticsSpec
  FlambdaClosuresSpec FlambdaImportsSpec.
From OxCamlFlambda2Types Require Import FlambdaBindingTime
  FlambdaTypeGrammar FlambdaEnvAliases FlambdaEnvAliasesSpec
  FlambdaEnvAliasesProofs FlambdaTypeMeaningSpec FlambdaTypeMeaningProofs
  FlambdaTypingEnv FlambdaTypingEnvSpec FlambdaTypingEnvInvariantSpec
  FlambdaTypingEnvInvariantProofs FlambdaTypingEnvKindedSpec
  FlambdaTypingEnvKindedProofs FlambdaTypingEnvOperationsSpec
  FlambdaTypingEnvOperationsProofs FlambdaMeetEnv FlambdaMeetSpec
  FlambdaMeetEnvSpec FlambdaMeetEnvProofs FlambdaMeetKeepsSpec.
From SimplifyAgainstModel Require Import FlambdaModelTagsSpec
  FlambdaModelExitsSpec FlambdaModelPrimitiveRunsSpec
  FlambdaModelPrimitiveRunsProofs SimplifyBindingSpec
  SimplifyUnaryBindsProofs SimplifyDefinitionsMachineSpec
  SimplifyBindingMachineSpec.
Import ListNotations.


From SimplifyAgainstModel Require Import BindingToyModel.

(* The variable of the model that the maker of a variable makes from the
   first start: the length of its table (one) and three. *)
Definition x2 : variable := 4%positive.

Lemma toy_model_premises_x2 :
  binding_model_premises toy_good toy_good' Typing_env.create x2 (unknown kni)
    toy_d.
Proof.
  split; [reflexivity | ]. split; [reflexivity | ].
  split; [exact create_fits | ].
  split; [exact (unknown_fits Typing_env.create kni) | ].
  split.
  { intros y Hy. rewrite free_variables_unknown in Hy. destruct Hy. }
  split.
  { intros statics hp hp' rd rd' vars v _ Hrun. unfold toy_d in Hrun.
    rewrite exec_named_simple in Hrun. cbn in Hrun.
    injection Hrun as <- _ _.
    apply (proj2 (unknown_satisfied statics vars _ kni)). reflexivity. }
  split; [intros tenv statics valuation H; exact H | ].
  split.
  { intros statics hp hp' rd rd' vars valuation v _ _ _ x w Hx.
    rewrite tag_names_unknown in Hx. destruct Hx. }
  intros tenv' statics hp hp' rd rd' vars valuation valuation' v _ _ _ _ _ _
    _.
  exact I.
Qed.
