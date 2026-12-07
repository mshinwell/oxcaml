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


(* The proofs of the statements of FlambdaModelIntCompPossibleSpec.v.
   Nothing here needs review but that each theorem has the statement
   of its name. This file names the model only, and it moves to the
   model with its Spec file. Nothing is assumed. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList OxCamlOption.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaContainerTypesSpec FlambdaValueSpec FlambdaPrimitive
  FlambdaPrimitiveSpec FlambdaPrimitiveLawsProofs FlambdaHeapSpec
  FlambdaSemanticsSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaTypeMeaningProofs FlambdaBindingTime
  FlambdaEnvAliases FlambdaEnvAliasesSpec FlambdaTypingEnv
  FlambdaTypingEnvSpec FlambdaTypingEnvInvariantSpec
  FlambdaTypingEnvExamplesSpec FlambdaTypingEnvRefinementSpec
  FlambdaProvers FlambdaProversSpec FlambdaSimplifyPrimitivesSpec
  FlambdaSimplifyPrimitivesProofs FlambdaSimplifyArithSpec
  FlambdaSimplifyArithProofs FlambdaSimplifyPassSpec
  FlambdaSimplifyPassProofs.
From SimplifyAgainstModel Require Import
  FlambdaModelIntCompPossibleSpec.
Import ListNotations.

Local Open Scope Z_scope.

Theorem int_comp_values : int_comp_values_statement.
Proof.
  intros width [c | s] a b; cbn [eval_int_comp].
  - destruct (eval_int_comparison width c a b); [ right | left ];
      reflexivity.
  - destruct (reading width s a ?= reading width s b);
      [ right; left | left | right; right ]; reflexivity.
Qed.

(* A comparison of tagged immediates that has a value was applied to
   two tagged immediates in range, and its value is the naked immediate
   of the comparison of their numbers. *)
Lemma int_comp_tagged_defined_in_range (statics : static_env)
    (behaviour : int_comparison_behaviour) (v1 v2 r : value) :
  eval_prim statics (Binary (Int_comp Standard_tagged_immediate behaviour))
    [v1; v2]
  = Some r ->
  ∃ i1 i2 : Z,
    v1 = Value_const (Tagged_immediate i1)
    ∧ v2 = Value_const (Tagged_immediate i2)
    ∧ in_range tagged_width i1 = true
    ∧ in_range tagged_width i2 = true
    ∧ r
      = Value_const
          (Naked_immediate (eval_int_comp tagged_width behaviour i1 i2)).
Proof.
  cbn [eval_prim eval_binary_primitive].
  destruct (int_of_value Standard_tagged_immediate v1) as [a | ] eqn:Ha;
    [ | discriminate ].
  destruct (int_of_value Standard_tagged_immediate v2) as [b | ] eqn:Hb;
    [ | discriminate ].
  intros [= <-].
  destruct (int_of_value_const _ _ _ Ha) as [-> Hrange_a].
  destruct (int_of_value_const _ _ _ Hb) as [-> Hrange_b].
  exists a, b. repeat split; assumption || reflexivity.
Qed.

(* So, in a state that satisfies the environment, to two of the numbers
   that the arguments may be. *)
Lemma int_comp_tagged_possible (tenv : Typing_env.t) (statics : static_env)
    (vars : env) (behaviour : int_comparison_behaviour) (arg1 arg2 : simple)
    (ty1 ty2 : flambda_type) (r : value) :
  env_satisfies_strictly tenv statics vars ->
  argument_type tenv arg1 ty1 ->
  argument_type tenv arg2 ty2 ->
  well_formed_input tenv ty1 ->
  well_formed_input tenv ty2 ->
  eval_named statics vars
    (Prim (Binary (Int_comp Standard_tagged_immediate behaviour))
       [arg1; arg2])
  = Some r ->
  ∃ i1 i2 : Z,
    possible_tagged_immediate tenv ty1 i1
    ∧ possible_tagged_immediate tenv ty2 i2
    ∧ r
      = Value_const
          (Naked_immediate (eval_int_comp tagged_width behaviour i1 i2)).
Proof.
  intros Hsat Hty1 Hty2 Hwf1 Hwf2 Hnamed. simpl in Hnamed.
  destruct (eval_simple vars arg1) as [v1 | ] eqn:Hv1; [ | discriminate ].
  destruct (eval_simple vars arg2) as [v2 | ] eqn:Hv2; [ | discriminate ].
  change (eval_prim statics
            (Binary (Int_comp Standard_tagged_immediate behaviour)) [v1; v2]
          = Some r) in Hnamed.
  destruct (int_comp_tagged_defined_in_range statics behaviour v1 v2 r
              Hnamed)
    as [i1 [i2 [-> [-> [Hrange1 [Hrange2 ->]]]]]].
  exists i1, i2.
  split;
    [ exact (argument_possible tenv statics vars arg1 ty1 i1 Hsat Hty1 Hwf1
               Hv1 Hrange1) | ].
  split;
    [ exact (argument_possible tenv statics vars arg2 ty2 i2 Hsat Hty2 Hwf2
               Hv2 Hrange2) | ].
  reflexivity.
Qed.

Theorem let_int_comp_tagged_none : let_int_comp_tagged_none_statement.
Proof.
  intros tenv behaviour arg1 arg2 ty1 ty2 Hty1 Hty2 Hwf1 Hwf2 Hnone
    comparison.
  (* The statement is the first branch of [outcome_sound]. *)
  change (outcome_sound tenv comparison Becomes_invalid).
  intros x declared body.
  apply let_no_value_pure; [ reflexivity | ].
  intros statics vars r Hsat Hnamed.
  destruct (int_comp_tagged_possible tenv statics vars behaviour arg1 arg2
              ty1 ty2 r Hsat Hty1 Hty2 Hwf1 Hwf2 Hnamed)
    as [i1 [i2 [Hi1 [Hi2 _]]]].
  exact (Hnone i1 i2 Hi1 Hi2).
Qed.

Theorem let_int_comp_tagged_one : let_int_comp_tagged_one_statement.
Proof.
  intros tenv behaviour arg1 arg2 ty1 ty2 c Hty1 Hty2 Hwf1 Hwf2 Hone
    comparison.
  (* The statement is the second branch of [outcome_sound]. *)
  change
    (outcome_sound tenv comparison
       (Becomes_simple (Const (Naked_immediate c)))).
  intros x declared body.
  apply let_constant_pure; [ reflexivity | ].
  intros statics vars v Hsat Hnamed.
  destruct (int_comp_tagged_possible tenv statics vars behaviour arg1 arg2
              ty1 ty2 v Hsat Hty1 Hty2 Hwf1 Hwf2 Hnamed)
    as [i1 [i2 [Hi1 [Hi2 ->]]]].
  rewrite (Hone i1 i2 Hi1 Hi2). reflexivity.
Qed.

Theorem int_comp_tagged_these_typed : int_comp_tagged_these_typed_statement.
Proof.
  intros tenv behaviour arg1 arg2 ty1 ty2 results Hty1 Hty2 Hwf1 Hwf2
    Hresults comparison.
  (* The statement is the third branch of [outcome_sound]. *)
  change
    (outcome_sound tenv comparison
       (Stays_with_type (these_naked_immediates results))).
  apply stays_with_type_pure; [ reflexivity | ].
  intros statics vars v Hsat Hnamed.
  destruct (int_comp_tagged_possible tenv statics vars behaviour arg1 arg2
              ty1 ty2 v Hsat Hty1 Hty2 Hwf1 Hwf2 Hnamed)
    as [i1 [i2 [Hi1 [Hi2 ->]]]].
  apply these_naked_immediates_satisfied.
  exists (eval_int_comp tagged_width behaviour i1 i2).
  split; [ reflexivity | exact (Hresults i1 i2 Hi1 Hi2) ].
Qed.
