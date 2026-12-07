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

(* Proofs of the statements of FlambdaTypeIntArithSpec.v. Nothing here
   needs review.

   The primitive does not read the heap, so its run is its value by
   [eval_named]. That value is read back through [eval_prim]: each
   argument has a number by [int_of_value], which is a tagged immediate
   in range (int_of_value_const), and the value is the tagged immediate
   of the result. The second statement follows from the first, since a
   tagged immediate has the type [any_tagged_immediate]. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaValueSpec
  FlambdaPrimitiveSpec FlambdaPrimitiveLawsProofs FlambdaHeapSpec
  FlambdaSemanticsStateSpec FlambdaSemanticsLetSpec FlambdaSemanticsSpec
  FlambdaSemanticsLawsProofs.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaTypeMeaningProofs FlambdaTypeIntArithSpec.
Import ListNotations.

Theorem int_arith_tagged_value : int_arith_tagged_value_statement.
Proof.
  intros statics hp hp' rd rd' vars op arg1 arg2 v Hexec.
  destruct (exec_named_eval_named statics hp hp' rd rd' vars
    (Binary (Int_arith Standard_tagged_immediate op)) [arg1; arg2] v
    eq_refl Hexec) as (Heval & _ & _).
  rewrite eval_named_prim in Heval. simpl in Heval.
  destruct (eval_simple vars arg1) as [v1 | ];
    [ | discriminate Heval ].
  destruct (eval_simple vars arg2) as [v2 | ];
    [ | discriminate Heval ].
  change (eval_prim statics
    (Binary (Int_arith Standard_tagged_immediate op)) [v1; v2]
    = Some v) in Heval.
  cbn [eval_prim eval_binary_primitive] in Heval.
  destruct (int_of_value Standard_tagged_immediate v1) as [i1 | ]
    eqn:Hint1; [ | discriminate Heval ].
  destruct (int_of_value Standard_tagged_immediate v2) as [i2 | ]
    eqn:Hint2; [ | discriminate Heval ].
  destruct (eval_int_arith (int_width Standard_tagged_immediate) op i1 i2)
    as [result | ] eqn:Hresult; [ | discriminate Heval ].
  injection Heval as <-.
  destruct (int_of_value_const Standard_tagged_immediate v1 i1 Hint1)
    as [Hv1 Hrange1].
  destruct (int_of_value_const Standard_tagged_immediate v2 i2 Hint2)
    as [Hv2 Hrange2].
  exists i1, i2, result.
  split; [ rewrite Hv1; reflexivity | ].
  split; [ rewrite Hv2; reflexivity | ].
  split; [ exact Hrange1 | ].
  split; [ exact Hrange2 | ].
  split; [ exact Hresult | reflexivity ].
Qed.

Theorem int_arith_tagged_any_typed : int_arith_tagged_any_typed_statement.
Proof.
  intros statics hp hp' rd rd' vars vars' op arg1 arg2 v Hexec.
  destruct (int_arith_tagged_value statics hp hp' rd rd' vars op arg1 arg2
    v Hexec) as (i1 & i2 & result & _ & _ & _ & _ & _ & Hv).
  apply any_tagged_immediate_satisfied. exists result. exact Hv.
Qed.
