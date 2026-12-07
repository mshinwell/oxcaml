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


(* The proof of the statement of FlambdaModelUnaryPrimitiveRunsSpec.v.
   Nothing here needs review but that the theorem has the statement of
   its name. This file names the model only, and one Proofs file that
   moves to the model with it; it moves to the model with its Spec
   file. Nothing is assumed.

   Where the proof comes from. It follows the proof of the model's
   FlambdaSimplifyPrimitivesProofs.let_get_tag_of_immediate, with the
   two cases of [unary_prim_exec] of that file written into it (the
   model's proof has them through [let_no_value_unary] and
   [unary_prim_exec_typed]). *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList OxCamlOption.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaContainerTypesSpec FlambdaValueSpec FlambdaPrimitive FlambdaPrimitiveSpec
  FlambdaHeapSpec FlambdaSemanticsSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaTypingEnv FlambdaTypingEnvSpec
  FlambdaProvers FlambdaProversSpec FlambdaProversProofs
  FlambdaSimplifyPrimitivesSpec FlambdaSimplifyPrimitivesProofs.
From SimplifyAgainstModel Require Import FlambdaModelPrimitiveRunsSpec
  FlambdaModelPrimitiveRunsProofs FlambdaModelUnaryPrimitiveRunsSpec.
Import ListNotations.

Theorem get_tag_of_immediate_runs : get_tag_of_immediate_runs_statement.
Proof.
  intros tenv arg ty Hty Hprove statics hp rd vars Hsat.
  destruct (exec_named statics hp rd vars (Prim (Unary Get_tag) [arg]))
    as [[[r hp'] rd'] | ] eqn:Hexec; [ exfalso | reflexivity ].
  destruct (unary_prim_exec statics hp hp' rd rd' vars Get_tag arg r Hexec)
    as (v & Hv & _ & _ & Hrun).
  destruct (argument_typed_satisfied tenv statics vars arg ty v Hsat Hty Hv)
    as [valuation [Hsatisfied [_ Htyped]]].
  destruct Hrun as [[_ Hprim] | (l & c & -> & _)].
  - rewrite (prove_is_int_get_tag statics valuation tenv ty v Hsatisfied
               Htyped Hprove) in Hprim.
    discriminate.
  - exact (proof_answer_no_location _ tenv ty true Hprove statics valuation l
             Hsatisfied Htyped).
Qed.
