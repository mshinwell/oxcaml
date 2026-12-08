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


(* The proof of the statement of FlambdaModelKindMismatchRunsSpec.v.
   Nothing here needs review but that the theorem has the statement of
   its name. This file names the model only, and one Proofs file that
   moves to the model with it; it moves to the model with its Spec
   file. Nothing is assumed. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList OxCamlOption.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaContainerTypesSpec FlambdaValueSpec FlambdaPrimitive FlambdaPrimitiveSpec
  FlambdaHeapSpec FlambdaHeapLawsProofs FlambdaSemanticsSpec
  FlambdaSemanticsLawsProofs.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaTypeMeaningProofs FlambdaTypingEnv
  FlambdaTypingEnvSpec FlambdaSimplifyPrimitivesSpec
  FlambdaSimplifyPrimitivesProofs.
From SimplifyAgainstModel Require Import FlambdaModelPrimitiveRunsSpec
  FlambdaModelPrimitiveRunsProofs FlambdaModelKindMismatchRunsSpec.
Import ListNotations.

Theorem kind_mismatch_never_runs : kind_mismatch_never_runs_statement.
Proof.
  intros tenv p args tys Hnot Htys Hkinds statics hp rd vars Hsat.
  destruct (exec_named statics hp rd vars (Prim p args))
    as [[[r hp'] rd'] | ] eqn:Hnamed; [ exfalso | reflexivity ].
  destruct (proj1 (exec_named_prim_some statics hp hp' rd rd' vars p args r)
              Hnamed) as (vs & Hvs & Hprim & _).
  destruct (exec_prim_kinds statics hp hp' p vs r Hnot Hprim) as [Hwell _].
  assert (Hsame :
    map kind_of_value vs = map FlambdaTypeGrammar.kind tys).
  { pose proof (eval_simples_values vars args vs Hvs) as Hvalues.
    clear Hvs Hnamed Hprim Hwell Hkinds. revert vs Hvalues.
    induction Htys as [ | arg ty args tys Hty Htys IH]; intros vs Hvalues;
      inversion Hvalues as [ | arg' v args' vs' Hv Hrest]; subst;
      [ reflexivity | ].
    simpl. f_equal; [ | exact (IH vs' Hrest) ].
    destruct (argument_typed_satisfied tenv statics vars arg ty v Hsat Hty
                Hv) as [valuation [_ [_ Htyped]]].
    exact (type_satisfied_kind statics valuation v ty Htyped). }
  rewrite Hsame in Hwell. congruence.
Qed.
