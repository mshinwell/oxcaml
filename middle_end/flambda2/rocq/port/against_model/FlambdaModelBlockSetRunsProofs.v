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


(* The proofs of the statements of FlambdaModelBlockSetRunsSpec.v.
   Nothing here needs review but that each theorem has the statement
   of its name. This file imports the model only, and two Spec files
   that move to the model with it: FlambdaModelPrimitiveRunsSpec.v
   and its own Spec file. Nothing is assumed. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList OxCamlOption.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaContainerTypesSpec FlambdaValueSpec FlambdaPrimitive FlambdaPrimitiveSpec
  FlambdaHeapSpec FlambdaHeapLawsProofs FlambdaSemanticsSpec
  FlambdaSemanticsLawsProofs.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaTypeMeaningProofs FlambdaTypingEnv.
From SimplifyAgainstModel Require Import FlambdaModelPrimitiveRunsSpec
  FlambdaModelBlockSetRunsSpec.
Import ListNotations.

Local Open Scope Z_scope.

Theorem block_set_value : block_set_value_statement.
Proof.
  intros statics hp hp' rd rd' vars kind init field args v Hexec.
  destruct (proj1 (exec_named_prim_some statics hp hp' rd rd' vars
                     (Heap (Block_set kind init field)) args v) Hexec)
    as (vs & _ & Hprim & _).
  unfold exec_prim in Hprim.
  destruct (forallb (argument_bound statics hp) vs); [ | discriminate ].
  cbn in Hprim.
  destruct vs as [ | block [ | new [ | more vs]]]; try discriminate.
  destruct block as [ | | | | | | | l | ]; try discriminate.
  destruct (lookup l hp) as [[[ | ] tag fields | kind' elements] | ];
    try discriminate.
  destruct (store_field kind field new tag fields) as [fields' | ];
    [ | discriminate ].
  cbn in Hprim. injection Hprim as Hunit _. symmetry. exact Hunit.
Qed.

Theorem block_set_runs_typed : block_set_runs_typed_statement.
Proof.
  intros tenv kind init field block new statics hp hp' rd rd' vars v _
    Hexec.
  apply (proj2 (this_const_satisfied statics vars v (Tagged_immediate 0))).
  exact (block_set_value statics hp hp' rd rd' vars kind init field
           [block; new] v Hexec).
Qed.

Theorem block_set_witness : block_set_witness_statement.
Proof. reflexivity. Qed.
