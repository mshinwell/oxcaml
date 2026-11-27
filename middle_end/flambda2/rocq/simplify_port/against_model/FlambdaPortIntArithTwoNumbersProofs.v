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


(* Proofs of the statements of FlambdaPortIntArithTwoNumbersSpec.v.
   Nothing here needs review but that each theorem has the statement of
   its name. This file follows no file of the compiler.

   Nothing is assumed in this file. The equation of the machine width,
   the ten claims and the other premises are premises of the theorems,
   as the statements have them: they are not theorems, and a list of
   what a theorem rests on does not show them.

   One thing of FlambdaPortIntArithExactlyProofs.v is used as it is:
   the lemma [model_constant], the first conclusion of the model's
   [let_int_arith_tagged] at the port's operation read as the model's. *)

From Stdlib Require Import ZArith Bool List.
From OxCamlFlambda2 Require Import FlambdaPrimitiveModel
  FlambdaPrimitiveSpec.
From OxCamlFlambda2 Require FlambdaModel FlambdaKindModel.
From OxCamlFlambda2Types Require Import FlambdaSimplifyArithSpec.
From OxCamlFlambda2Types Require FlambdaTypeGrammar FlambdaTypingEnv
  FlambdaTypingEnvInvariantSpec FlambdaSimplifyPrimitivesSpec.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.Simplify_binary_primitive.
From SimplifyPort.decl Require Flambda_primitive Number_adjuncts Scalar
  Target_system.
From SimplifyPortAgainstModel Require Import FlambdaPortIntArithTableSpec
  FlambdaPortIntArithInvalidSpec FlambdaPortIntArithInvalidProofs
  FlambdaPortIntArithInvalidTermSpec FlambdaPortIntArithExactlySpec
  FlambdaPortIntArithExactlyProofs FlambdaPortIntArithTwoNumbersSpec.
Import ListNotations.

Local Open Scope Z_scope.

(* ======================================================================== *)
(* 1. The port's [op] is sound for the model's operation on two numbers     *)
(* ======================================================================== *)

(* One of the six cases in which the port's [op] wraps what a declared
   function returned: [claim] is the claim of that function at the two
   numbers. Rocq takes the call and what follows it from the goal. *)
Local Ltac wrapped_number claim :=
  eapply if_returns_bind; [exact claim | ];
  let c := fresh "c" in
  let Hc := fresh "Hc" in
  let e := fresh "e" in
  let He := fresh "He" in
  let r := fresh "r" in
  let Hr := fresh "Hr" in
  intros c Hc; cbv beta in Hc; cbv beta; apply if_returns_ret;
  intros e He r Hr; injection He as <-;
  rewrite Hc in Hr; injection Hr as <-; reflexivity.

(* By cases on the operation: Rocq computes the port's [op] at each, and
   each case is one of the ten claims at the two numbers. *)
Theorem op_of_two_numbers_sound : op_of_two_numbers_statement.
Proof.
  intros machine_width value compatible Hwidth Hadd Hsub Hmul Hand Hor Hxor
    Hdiv Hmod Hudiv Humod op c1 c2 Hc1 Hc2 Hr1 Hr2.
  destruct op as [ | | | [ | ] | [ | ] | | | ];
    unfold Tagged.op; cbv beta iota zeta.
  - wrapped_number (Hadd Hwidth c1 c2 Hc1 Hc2 Hr1 Hr2).
  - wrapped_number (Hsub Hwidth c1 c2 Hc1 Hc2 Hr1 Hr2).
  - wrapped_number (Hmul Hwidth c1 c2 Hc1 Hc2 Hr1 Hr2).
  - exact (Hdiv Hwidth c1 c2 Hc1 Hc2 Hr1 Hr2).
  - exact (Hudiv Hwidth c1 c2 Hc1 Hc2 Hr1 Hr2).
  - exact (Hmod Hwidth c1 c2 Hc1 Hc2 Hr1 Hr2).
  - exact (Humod Hwidth c1 c2 Hc1 Hc2 Hr1 Hr2).
  - wrapped_number (Hand Hwidth c1 c2 Hc1 Hc2 Hr1 Hr2).
  - wrapped_number (Hor Hwidth c1 c2 Hc1 Hc2 Hr1 Hr2).
  - wrapped_number (Hxor Hwidth c1 c2 Hc1 Hc2 Hr1 Hr2).
Qed.

(* ======================================================================== *)
(* 2. For six operations the port's [op] answers a number                   *)
(* ======================================================================== *)

Theorem op_answers_a_number : op_answers_a_number_statement.
Proof.
  intros machine_width op c1 c2 Hop.
  destruct op as [ | | | s | s | | | ]; try (destruct Hop; fail);
    unfold Tagged.op; cbv beta iota zeta;
    apply if_returns_bind_any; intro e; apply if_returns_ret;
    exists e; reflexivity.
Qed.

(* ======================================================================== *)
(* 3. The model's term for two numbers                                      *)
(* ======================================================================== *)

(* Under a cover, a number that is possible for the type is the reading
   of the one number, and that reading is in the range. *)
Lemma cover_is_in_range (value : Num.t -> Z)
    (tenv : FlambdaTypingEnv.Typing_env.t)
    (ty_m : FlambdaTypeGrammar.flambda_type) (c : Num.t) (i : Z) :
  one_number_covers value tenv ty_m c ->
  possible_tagged_immediate tenv ty_m i ->
  value c = i /\ in_range tagged_width (value c) = true.
Proof.
  intros Hcover Hi. pose proof (Hcover i Hi) as Heq.
  split; [exact Heq | ]. rewrite Heq. destruct Hi as [Hin _]. exact Hin.
Qed.

(* Where both readings are in the range, theorem 1 gives what every
   result of the model's operation is, and the two covers make it the
   premise of the model's first conclusion. Where a reading is out of
   the range, no number is possible for its type, and the premise of
   the model's first conclusion holds of every constant. *)
Theorem model_let_of_two_numbers : model_let_of_two_numbers_statement.
Proof.
  intros machine_width value compatible Hwidth Hadd Hsub Hmul Hand Hor Hxor
    Hdiv Hmod Hudiv Humod op c1 c2 Hc1 Hc2.
  destruct (in_range tagged_width (value c1)) eqn:Hr1;
    [destruct (in_range tagged_width (value c2)) eqn:Hr2 | ].
  - (* Both readings are in the range. *)
    eapply if_returns_weaken.
    + exact (op_of_two_numbers_sound machine_width value compatible Hwidth
               Hadd Hsub Hmul Hand Hor Hxor Hdiv Hmod Hudiv Humod op c1 c2
               Hc1 Hc2 Hr1 Hr2).
    + intros answer Hanswer e He tenv ty1_m ty2_m Hcover1 Hcover2 arg1_m
        arg2_m Hat1 Hat2 Htwf.
      apply (model_constant tenv op arg1_m arg2_m ty1_m ty2_m (value e) Hat1
               Hat2 Htwf).
      intros i1 i2 Hi1 Hi2 r' Hr'.
      rewrite <- (Hcover1 i1 Hi1), <- (Hcover2 i2 Hi2) in Hr'.
      exact (Hanswer e He r' Hr').
  - (* The second reading is out of the range. *)
    apply if_returns_any.
    intros answer e He tenv ty1_m ty2_m Hcover1 Hcover2 arg1_m arg2_m Hat1
      Hat2 Htwf.
    apply (model_constant tenv op arg1_m arg2_m ty1_m ty2_m (value e) Hat1
             Hat2 Htwf).
    intros i1 i2 Hi1 Hi2 r' Hr'.
    destruct (cover_is_in_range value tenv ty2_m c2 i2 Hcover2 Hi2)
      as [_ Hin].
    rewrite Hr2 in Hin. discriminate Hin.
  - (* The first reading is out of the range. *)
    apply if_returns_any.
    intros answer e He tenv ty1_m ty2_m Hcover1 Hcover2 arg1_m arg2_m Hat1
      Hat2 Htwf.
    apply (model_constant tenv op arg1_m arg2_m ty1_m ty2_m (value e) Hat1
             Hat2 Htwf).
    intros i1 i2 Hi1 Hi2 r' Hr'.
    destruct (cover_is_in_range value tenv ty1_m c1 i1 Hcover1 Hi1)
      as [_ Hin].
    rewrite Hr1 in Hin. discriminate Hin.
Qed.
