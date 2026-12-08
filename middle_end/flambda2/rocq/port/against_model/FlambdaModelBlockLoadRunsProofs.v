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


(* The proofs of the statements of FlambdaModelBlockLoadRunsSpec.v.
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
  FlambdaTypeWellFormedSpec FlambdaTypeMeaningSpec FlambdaTypeMeaningProofs
  FlambdaTypingEnv FlambdaTypingEnvKindedSpec FlambdaMeetSpec.
From SimplifyAgainstModel Require Import FlambdaModelPrimitiveRunsSpec
  FlambdaModelBlockLoadRunsSpec.
Import ListNotations.

Local Open Scope Z_scope.

Theorem load_of_constant_no_value : load_of_constant_no_value_statement.
Proof.
  intros statics hp rd vars kind mut field c.
  unfold block_load. cbn. destruct kind as [tag size field_kind].
  reflexivity.
Qed.

Theorem load_of_constant_never_runs : load_of_constant_never_runs_statement.
Proof.
  intros tenv kind mut field c statics hp rd vars _.
  exact (load_of_constant_no_value statics hp rd vars kind mut field c).
Qed.

Theorem block_load_runs_typed : block_load_runs_typed_statement.
Proof.
  intros tenv kind mut field arg statics hp hp' rd rd' vars v _ Hexec.
  apply unknown_satisfied.
  destruct (proj1 (exec_named_prim_some statics hp hp' rd rd' vars
                     (Unary (Block_load kind mut field)) [arg] v) Hexec)
    as (vs & _ & Hprim & _).
  rewrite (exec_prim_result_kind statics hp hp' _ vs v Hprim).
  destruct kind as [tag size field_kind]. reflexivity.
Qed.

Theorem unknown_fits : unknown_fits_statement.
Proof.
  intros tenv k. split; [ | split; [ | split ] ].
  - destruct k as [ | n | | ]; try destruct n; reflexivity.
  - intros x Hin.
    destruct k as [ | n | | ]; try destruct n; destruct Hin.
  - intros s kind Hin.
    destruct k as [ | n | | ]; try destruct n; destruct Hin.
  - intros n kind Hin.
    destruct k as [ | m | | ]; try destruct m; destruct Hin.
Qed.

Theorem block_load_witnesses : block_load_witnesses_statement.
Proof. split; reflexivity. Qed.
