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


(* The proofs of the statements of FlambdaModelIntArithKindsSpec.v.
   Nothing here needs review but that each theorem has the statement of
   its name. This file names the model only, and the Proofs files that
   move to the model with it. Nothing is assumed. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList OxCamlOption.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaContainerTypesSpec FlambdaValueSpec FlambdaPrimitive
  FlambdaPrimitiveSpec FlambdaPrimitiveLawsProofs FlambdaHeapSpec
  FlambdaSemanticsSpec FlambdaSemanticsLawsProofs.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaTypeMeaningProofs FlambdaTypeCreatorsProofs
  FlambdaTypeWellFormedProofs FlambdaTypingEnv FlambdaTypingEnvSpec
  FlambdaTypingEnvInvariantSpec FlambdaMeetSpec FlambdaProvers
  FlambdaProversSpec FlambdaProversProofs FlambdaSimplifyPrimitivesSpec
  FlambdaSimplifyPrimitivesProofs FlambdaSimplifyArithSpec
  FlambdaSimplifyArithProofs.
From SimplifyAgainstModel Require Import
  FlambdaModelIntArithOtherPrimitiveProofs FlambdaModelPrimitiveRunsSpec
  FlambdaModelPrimitiveRunsProofs FlambdaModelResultTypesFitProofs
  FlambdaModelIntArithKindsSpec.
Import ListNotations.

Local Open Scope Z_scope.

(* ======================================================================== *)
(* Integers of a kind                                                       *)
(* ======================================================================== *)

(* An integer in the range of a kind is an integer of that kind. *)
Lemma int_of_value_kinds (k : standard_int) (i : Z) :
  in_range (int_width k) i = true ->
  int_of_value k (Value_const (const_of_int k i)) = Some i.
Proof.
  intros Hrange.
  destruct k; cbn [int_of_value const_of_int]; rewrite Hrange; reflexivity.
Qed.

(* The binary arithmetic on two integers of a kind in range has the value
   of the operation. *)
Lemma eval_prim_int_arith_kinds (statics : static_env) (k : standard_int)
    (op : binary_int_arith_op) (a b r : Z) :
  in_range (int_width k) a = true ->
  in_range (int_width k) b = true ->
  eval_int_arith (int_width k) op a b = Some r ->
  eval_prim statics (Binary (Int_arith k op))
    [Value_const (const_of_int k a); Value_const (const_of_int k b)]
  = Some (Value_const (const_of_int k r)).
Proof.
  intros Ha Hb Hr. cbn [eval_prim eval_binary_primitive].
  rewrite (int_of_value_kinds k a Ha), (int_of_value_kinds k b Hb).
  cbv beta iota. rewrite Hr. reflexivity.
Qed.

(* The unary arithmetic on an integer of a kind in range has the value of
   the operation. *)
Lemma eval_prim_unary_int_arith_kinds (statics : static_env)
    (k : standard_int) (op : unary_int_arith_op) (a : Z) :
  in_range (int_width k) a = true ->
  eval_prim statics (Unary (Unary_int_arith k op))
    [Value_const (const_of_int k a)]
  = Some (Value_const (const_of_int k (eval_unary_int_arith k op a))).
Proof.
  intros Ha. cbn [eval_prim eval_unary_primitive].
  rewrite (int_of_value_kinds k a Ha). reflexivity.
Qed.

(* The negation at a kind of an argument that is an integer of the kind
   in range. *)
Lemma exec_negation_at (statics : static_env) (hp : heap)
    (rd : read_record) (vars : env) (k : standard_int) (arg : simple)
    (i r : Z) :
  eval_simple vars arg = Some (Value_const (const_of_int k i)) ->
  in_range (int_width k) i = true ->
  eval_int_arith (int_width k) Sub 0 i = Some r ->
  exec_named statics hp rd vars (negation_at k arg)
  = Some (Value_const (const_of_int k r), hp, rd).
Proof.
  intros Harg Hrange Hsub. unfold negation_at.
  apply (exec_named_prim_no_location statics hp rd vars _ _
           [Value_const (const_of_int k 0);
            Value_const (const_of_int k i)]).
  - reflexivity.
  - simpl. rewrite Harg. reflexivity.
  - intros l [Hl | [Hl | []]]; discriminate Hl.
  - apply eval_prim_int_arith_kinds; [ | exact Hrange | exact Hsub ].
    destruct k; reflexivity.
Qed.

(* The complement at a kind of such an argument. *)
Lemma exec_complement_at (statics : static_env) (hp : heap)
    (rd : read_record) (vars : env) (k : standard_int) (arg : simple)
    (i : Z) :
  eval_simple vars arg = Some (Value_const (const_of_int k i)) ->
  in_range (int_width k) i = true ->
  exec_named statics hp rd vars (complement_at k arg)
  = Some
      (Value_const (const_of_int k (eval_unary_int_arith k Not i)), hp, rd).
Proof.
  intros Harg Hrange. unfold complement_at.
  apply (exec_named_prim_no_location statics hp rd vars _ _
           [Value_const (const_of_int k i)]).
  - reflexivity.
  - simpl. rewrite Harg. reflexivity.
  - intros l [Hl | []]. discriminate Hl.
  - apply eval_prim_unary_int_arith_kinds. exact Hrange.
Qed.

(* ======================================================================== *)
(* The numbers that an argument may be                                      *)
(* ======================================================================== *)

(* An argument that is an integer of the kind in range, in a state that
   satisfies the environment, is one of the numbers that it may be. *)
Lemma argument_possible_kinds (k : standard_int) (tenv : Typing_env.t)
    (statics : static_env) (vars : env) (arg : simple) (ty : flambda_type)
    (i : Z) :
  env_satisfies_strictly tenv statics vars ->
  argument_type tenv arg ty ->
  well_formed_input tenv ty ->
  eval_simple vars arg = Some (Value_const (const_of_int k i)) ->
  in_range (int_width k) i = true ->
  possible_int k tenv ty i.
Proof.
  intros Hsat Hty Hwf Hv Hrange.
  destruct k;
    [ exact (argument_possible tenv statics vars arg ty i Hsat Hty Hwf Hv
               Hrange) | .. ];
    split; try exact Hrange;
    destruct (argument_type_satisfied tenv statics vars arg ty _ Hsat Hty Hv)
      as [valuation [Hsatisfied [_ Htyped]]];
    unfold kind_prover.
  - pose proof (meet_naked_immediates_sound statics valuation tenv ty _
                  Hsatisfied Hwf Htyped eq_refl) as Hanswer.
    destruct (Provers.meet_naked_immediates tenv ty)
      as [[imms | | ] | ]; try exact I; [ | exact Hanswer ].
    destruct Hanswer as [j [[= <-] Hin]]. exact Hin.
  - pose proof (meet_naked_number_sound Kind_naked_int8 ltac:(discriminate)
                  statics valuation tenv ty _ Hsatisfied I Htyped eq_refl)
      as Hanswer.
    destruct (Provers.meet_naked_number Kind_naked_int8 tenv ty)
      as [[imms | | ] | ]; try exact I; [ | exact Hanswer ].
    destruct Hanswer as [c [n [[= <-] [_ [[= <-] Hin]]]]]. exact Hin.
  - pose proof (meet_naked_number_sound Kind_naked_int16 ltac:(discriminate)
                  statics valuation tenv ty _ Hsatisfied I Htyped eq_refl)
      as Hanswer.
    destruct (Provers.meet_naked_number Kind_naked_int16 tenv ty)
      as [[imms | | ] | ]; try exact I; [ | exact Hanswer ].
    destruct Hanswer as [c [n [[= <-] [_ [[= <-] Hin]]]]]. exact Hin.
  - pose proof (meet_naked_number_sound Kind_naked_int32 ltac:(discriminate)
                  statics valuation tenv ty _ Hsatisfied I Htyped eq_refl)
      as Hanswer.
    destruct (Provers.meet_naked_number Kind_naked_int32 tenv ty)
      as [[imms | | ] | ]; try exact I; [ | exact Hanswer ].
    destruct Hanswer as [c [n [[= <-] [_ [[= <-] Hin]]]]]. exact Hin.
  - pose proof (meet_naked_number_sound Kind_naked_int64 ltac:(discriminate)
                  statics valuation tenv ty _ Hsatisfied I Htyped eq_refl)
      as Hanswer.
    destruct (Provers.meet_naked_number Kind_naked_int64 tenv ty)
      as [[imms | | ] | ]; try exact I; [ | exact Hanswer ].
    destruct Hanswer as [c [n [[= <-] [_ [[= <-] Hin]]]]]. exact Hin.
  - pose proof (meet_naked_number_sound Kind_naked_nativeint
                  ltac:(discriminate) statics valuation tenv ty _ Hsatisfied
                  I Htyped eq_refl)
      as Hanswer.
    destruct (Provers.meet_naked_number Kind_naked_nativeint tenv ty)
      as [[imms | | ] | ]; try exact I; [ | exact Hanswer ].
    destruct Hanswer as [c [n [[= <-] [_ [[= <-] Hin]]]]]. exact Hin.
Qed.

(* The arithmetic at a kind that has a value was applied to two integers
   of the kind in range, and its value is the constant of the result. *)
Lemma int_arith_kinds_defined (statics : static_env) (k : standard_int)
    (op : binary_int_arith_op) (v1 v2 r : value) :
  eval_prim statics (Binary (Int_arith k op)) [v1; v2] = Some r ->
  exists i1 i2 result : Z,
    v1 = Value_const (const_of_int k i1)
    /\ v2 = Value_const (const_of_int k i2)
    /\ in_range (int_width k) i1 = true
    /\ in_range (int_width k) i2 = true
    /\ eval_int_arith (int_width k) op i1 i2 = Some result
    /\ r = Value_const (const_of_int k result).
Proof.
  cbn [eval_prim eval_binary_primitive].
  destruct (int_of_value k v1) as [a | ] eqn:Ha; [ | discriminate ].
  destruct (int_of_value k v2) as [b | ] eqn:Hb; [ | discriminate ].
  destruct (eval_int_arith (int_width k) op a b)
    as [result | ] eqn:Hresult; [ | discriminate ].
  intros [= <-].
  destruct (int_of_value_const _ _ _ Ha) as [-> Hrange_a].
  destruct (int_of_value_const _ _ _ Hb) as [-> Hrange_b].
  exists a, b, result. repeat split; assumption.
Qed.

(* The arithmetic that runs was applied to two of the numbers that the
   arguments may be, its value is the constant of the result, and the
   heap and the record are as they came. *)
Lemma int_arith_kinds_run (k : standard_int) (tenv : Typing_env.t)
    (statics : static_env) (hp hp' : heap) (rd rd' : read_record)
    (vars : env) (op : binary_int_arith_op) (arg1 arg2 : simple)
    (ty1 ty2 : flambda_type) (v : value) :
  env_satisfies_strictly tenv statics vars ->
  argument_typed tenv arg1 ty1 ->
  argument_typed tenv arg2 ty2 ->
  well_formed_input tenv ty1 ->
  well_formed_input tenv ty2 ->
  exec_named statics hp rd vars (Prim (Binary (Int_arith k op)) [arg1; arg2])
  = Some (v, hp', rd') ->
  exists i1 i2 result : Z,
    possible_int k tenv ty1 i1
    /\ possible_int k tenv ty2 i2
    /\ eval_simple vars arg1 = Some (Value_const (const_of_int k i1))
    /\ eval_simple vars arg2 = Some (Value_const (const_of_int k i2))
    /\ eval_int_arith (int_width k) op i1 i2 = Some result
    /\ v = Value_const (const_of_int k result)
    /\ hp' = hp
    /\ rd' = rd.
Proof.
  intros Hsat Hty1 Hty2 Hwf1 Hwf2 Hexec.
  destruct (binary_typed_run tenv statics hp rd vars
              (Binary (Int_arith k op)) arg1 arg2 ty1 ty2 Hsat Hty1 Hty2)
    as (a1 & a2 & Ha1 & Ha2 & Hsame1 & Hsame2 & Hrun).
  rewrite Hrun in Hexec.
  destruct (exec_named_pure statics hp hp' rd rd' vars
              (Prim (Binary (Int_arith k op)) [a1; a2]) v eq_refl Hexec)
    as (Heval & -> & ->).
  simpl in Heval.
  destruct (eval_simple vars a1) as [w1 | ] eqn:Hw1; [ | discriminate ].
  destruct (eval_simple vars a2) as [w2 | ] eqn:Hw2; [ | discriminate ].
  change (eval_prim statics (Binary (Int_arith k op)) [w1; w2] = Some v)
    in Heval.
  destruct (int_arith_kinds_defined statics k op w1 w2 v Heval)
    as [i1 [i2 [result [-> [-> [Hr1 [Hr2 [Hop ->]]]]]]]].
  exists i1, i2, result.
  split;
    [ exact (argument_possible_kinds k tenv statics vars a1 ty1 i1 Hsat Ha1
               Hwf1 Hw1 Hr1) | ].
  split;
    [ exact (argument_possible_kinds k tenv statics vars a2 ty2 i2 Hsat Ha2
               Hwf2 Hw2 Hr2) | ].
  rewrite Hsame1, Hsame2. repeat split; assumption || reflexivity.
Qed.

(* ======================================================================== *)
(* The statements                                                           *)
(* ======================================================================== *)

Theorem int_arith_kinds_runs : int_arith_kinds_runs_statement.
Proof.
  intros k tenv op arg1 arg2 ty1 ty2 Hty1 Hty2 Hwf1 Hwf2 arith results.
  split; [ | split; [ | split ] ].
  - intros result Hresults statics hp hp' rd rd' vars v Hsat Hexec.
    destruct (int_arith_kinds_run k tenv statics hp hp' rd rd' vars op arg1
                arg2 ty1 ty2 v Hsat Hty1 Hty2 Hwf1 Hwf2 Hexec)
      as (i1 & i2 & r & Hi1 & Hi2 & _ & _ & Hop & -> & -> & ->).
    rewrite (Hresults i1 i2 Hi1 Hi2 r Hop). reflexivity.
  - intros Hresults statics hp hp' rd rd' vars v Hsat Hexec.
    destruct (int_arith_kinds_run k tenv statics hp hp' rd rd' vars op arg1
                arg2 ty1 ty2 v Hsat Hty1 Hty2 Hwf1 Hwf2 Hexec)
      as (i1 & i2 & r & Hi1 & Hi2 & _ & Hv2 & Hop & -> & -> & ->).
    rewrite (Hresults i1 i2 Hi1 Hi2 r Hop).
    exact (exec_named_simple_value statics hp rd vars arg2 _ Hv2).
  - intros Hresults statics hp hp' rd rd' vars v Hsat Hexec.
    destruct (int_arith_kinds_run k tenv statics hp hp' rd rd' vars op arg1
                arg2 ty1 ty2 v Hsat Hty1 Hty2 Hwf1 Hwf2 Hexec)
      as (i1 & i2 & r & Hi1 & Hi2 & Hv1 & _ & Hop & -> & -> & ->).
    rewrite (Hresults i1 i2 Hi1 Hi2 r Hop).
    exact (exec_named_simple_value statics hp rd vars arg1 _ Hv1).
  - intros Hresults statics hp rd vars Hsat.
    destruct (exec_named statics hp rd vars arith) as [[[v hp'] rd'] | ]
      eqn:Hexec; [ exfalso | reflexivity ].
    destruct (int_arith_kinds_run k tenv statics hp hp' rd rd' vars op arg1
                arg2 ty1 ty2 v Hsat Hty1 Hty2 Hwf1 Hwf2 Hexec)
      as (i1 & i2 & r & Hi1 & Hi2 & _ & _ & Hop & _).
    rewrite (Hresults i1 i2 Hi1 Hi2) in Hop. discriminate Hop.
Qed.

Theorem int_arith_kinds_prim_runs : int_arith_kinds_prim_runs_statement.
Proof.
  intros k tenv op arg1 arg2 ty1 ty2 Hty1 Hty2 Hwf1 Hwf2 arith results.
  split; [ | split; [ | split ] ];
    intros Hresults statics hp hp' rd rd' vars v Hsat Hexec;
    destruct (int_arith_kinds_run k tenv statics hp hp' rd rd' vars op arg1
                arg2 ty1 ty2 v Hsat Hty1 Hty2 Hwf1 Hwf2 Hexec)
      as (i1 & i2 & r & Hi1 & Hi2 & Hv1 & Hv2 & Hop & -> & -> & ->).
  - exact (exec_negation_at statics hp rd vars k arg2 i2 r Hv2 (proj1 Hi2)
             (Hresults i1 i2 Hi1 Hi2 r Hop)).
  - exact (exec_negation_at statics hp rd vars k arg1 i1 r Hv1 (proj1 Hi1)
             (Hresults i1 i2 Hi1 Hi2 r Hop)).
  - rewrite (Hresults i1 i2 Hi1 Hi2 r Hop).
    exact (exec_complement_at statics hp rd vars k arg2 i2 Hv2 (proj1 Hi2)).
  - rewrite (Hresults i1 i2 Hi1 Hi2 r Hop).
    exact (exec_complement_at statics hp rd vars k arg1 i1 Hv1 (proj1 Hi1)).
Qed.

(* A constant of a kind has the type of the numbers of a list that has
   its integer. *)
Lemma these_of_kind_const (statics : static_env) (vars : env)
    (k : standard_int) (r : Z) (results : list Z) :
  In r results ->
  type_satisfied statics vars (Value_const (const_of_int k r))
    (these_of_kind k results).
Proof.
  intros Hin. destruct k; unfold these_of_kind;
    [ apply these_tagged_immediates_satisfied; exists r; split;
      [ reflexivity | exact Hin ] | .. ];
    apply these_naked_numbers_satisfied; eexists; exists r;
    (split; [ reflexivity | split; [ reflexivity | split;
      [ reflexivity | exact Hin ] ] ]).
Qed.

Theorem int_arith_kinds_these_runs : int_arith_kinds_these_runs_statement.
Proof.
  intros k tenv op arg1 arg2 ty1 ty2 results Hty1 Hty2 Hwf1 Hwf2 Hresults
    statics hp hp' rd rd' vars v Hsat Hexec.
  destruct (int_arith_kinds_run k tenv statics hp hp' rd rd' vars op arg1
              arg2 ty1 ty2 v Hsat Hty1 Hty2 Hwf1 Hwf2 Hexec)
    as (i1 & i2 & r & Hi1 & Hi2 & _ & _ & Hop & -> & _).
  apply these_of_kind_const. exact (Hresults i1 i2 r Hi1 Hi2 Hop).
Qed.

Theorem int_arith_kinds_any_runs : int_arith_kinds_any_runs_statement.
Proof.
  intros k tenv op arg1 arg2 statics hp hp' rd rd' vars v Hsat Hexec.
  destruct (exec_named_pure statics hp hp' rd rd' vars
              (Prim (Binary (Int_arith k op)) [arg1; arg2]) v eq_refl Hexec)
    as (Heval & _ & _).
  simpl in Heval.
  destruct (eval_simple vars arg1) as [v1 | ]; [ | discriminate Heval ].
  destruct (eval_simple vars arg2) as [v2 | ]; [ | discriminate Heval ].
  change (eval_prim statics (Binary (Int_arith k op)) [v1; v2] = Some v)
    in Heval.
  destruct (int_arith_kinds_defined statics k op v1 v2 v Heval)
    as [i1 [i2 [result [_ [_ [_ [_ [_ ->]]]]]]]].
  destruct k; unfold any_of_kind;
    [ apply any_tagged_immediate_satisfied; exists result; reflexivity | .. ];
    apply unknown_satisfied; reflexivity.
Qed.

Lemma these_naked_numbers_fits (tenv : Typing_env.t)
    (nk : naked_number_kind) (l : list Z) :
  type_fits tenv (these_naked_numbers nk l).
Proof.
  destruct l as [ | i [ | i' l]].
  - destruct nk; apply no_name_fits; reflexivity.
  - destruct nk; exact (this_const_fits tenv _).
  - apply no_name_fits; [ apply these_naked_numbers_well_formed | .. ];
      destruct nk; cbn; rewrite ?app_nil_r; reflexivity.
Qed.

Lemma these_naked_numbers_free (nk : naked_number_kind) (l : list Z) :
  free_variables (these_naked_numbers nk l) = [].
Proof.
  destruct l as [ | i [ | i' l]]; destruct nk; cbn; rewrite ?app_nil_r;
    reflexivity.
Qed.

Lemma these_tagged_immediates_free (l : list Z) :
  free_variables (these_tagged_immediates l) = [].
Proof.
  destruct l as [ | i [ | i' l]]; cbn; rewrite ?app_nil_r; reflexivity.
Qed.

Theorem kinds_result_types_fit : kinds_result_types_fit_statement.
Proof.
  intros k tenv l.
  destruct k; unfold these_of_kind, any_of_kind;
    [ pose proof (result_types_fit tenv l) as (Hfit & _ & Hany);
      split; [ exact Hfit | ]; split; [ exact Hany | ];
      split; [ apply these_tagged_immediates_kind | ];
      split; [ reflexivity | ];
      split; [ apply these_tagged_immediates_free | reflexivity ]
    | .. ];
    (split; [ apply these_naked_numbers_fits | ];
     split; [ apply no_name_fits; reflexivity | ];
     split; [ apply kind_these_naked_numbers | ];
     split; [ reflexivity | ];
     split; [ apply these_naked_numbers_free | reflexivity ]).
Qed.
