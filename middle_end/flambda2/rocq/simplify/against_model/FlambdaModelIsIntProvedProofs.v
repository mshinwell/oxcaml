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


(* The proofs of the statements of FlambdaModelIsIntProvedSpec.v.
   Nothing here needs review but that each theorem has the statement
   of its name. This file names the model only, and it moves to the
   model with its Spec file. Nothing is assumed. *)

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
  FlambdaProvers FlambdaProversSpec FlambdaProversProofs
  FlambdaSimplifyPrimitivesSpec FlambdaSimplifyPrimitivesProofs
  FlambdaSimplifyPassSpec FlambdaSimplifyPassProofs.
From SimplifyAgainstModel Require Import FlambdaModelIsIntProvedSpec.
Import ListNotations.

Local Open Scope Z_scope.

Theorem is_int_proved_value : is_int_proved_value_statement.
Proof.
  intros tenv arg ty b Hty Hprove is_int statics hp hp' rd rd' vars v Hsat
    Hexec.
  (* The type of the argument has no location, so the run is the
     evaluation. *)
  destruct (unary_prim_exec_typed tenv statics hp hp' rd rd' vars
              (Is_int false) arg ty v Hsat Hty
              (proof_answer_no_location _ tenv ty b Hprove) Hexec)
    as (Hnamed & _ & _).
  destruct (unary_prim_typed tenv statics vars (Is_int false) arg ty v Hsat
              Hty Hnamed)
    as [valuation [w [Hsatisfied [Htyped Hprim]]]].
  (* [naked_bool b] is that constant, by its definition. *)
  change (v = naked_bool b).
  exact (prove_is_int_is_int statics valuation tenv ty b w v Hsatisfied
           Htyped Hprove Hprim).
Qed.

Theorem is_int_proved_typed : is_int_proved_typed_statement.
Proof.
  intros tenv arg ty b Hty Hprove is_int.
  (* The statement is the third branch of [outcome_sound]. *)
  change
    (outcome_sound tenv is_int
       (Stays_with_type (this_naked_immediate (if b then 1 else 0)))).
  intros statics hp hp' rd rd' vars v Hsat Hexec.
  apply this_const_satisfied.
  exact (is_int_proved_value tenv arg ty b Hty Hprove statics hp hp' rd rd'
           vars v Hsat Hexec).
Qed.
