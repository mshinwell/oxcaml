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


(* Proofs of the statements of FlambdaModelIntArithOtherPrimitiveSpec.v.
   Nothing here needs review but that each theorem has the statement of
   its name. This file names the model only, and it moves to the model
   with its Spec file. Nothing is assumed. *)

From Stdlib Require Import ZArith List Bool Lia.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList OxCamlOption.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaContainerTypesSpec FlambdaValueSpec FlambdaPrimitive
  FlambdaPrimitiveSpec FlambdaPrimitiveLawsProofs FlambdaHeapSpec
  FlambdaSemanticsSpec FlambdaSemanticsLawsProofs.
From OxCamlFlambda2 Require Import FlambdaHeapLawsSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaBindingTime FlambdaEnvAliases
  FlambdaEnvAliasesSpec FlambdaTypingEnv FlambdaTypingEnvSpec
  FlambdaTypingEnvInvariantSpec FlambdaTypingEnvExamplesSpec
  FlambdaTypingEnvRefinementSpec FlambdaProvers
  FlambdaProversSpec FlambdaSimplifyPrimitivesSpec FlambdaSimplifyArithSpec
  FlambdaSimplifyArithProofs.
From SimplifyAgainstModel Require Import
  FlambdaModelIntArithOtherPrimitiveSpec.
Import ListNotations.

Local Open Scope Z_scope.

(* ======================================================================== *)
(* The identities                                                           *)
(* ======================================================================== *)

Theorem int_arith_prim_identities : int_arith_prim_identities_statement.
Proof.
  intros kind j width. subst width.
  split; [ | split; [ | split; [ | split ] ] ].
  - assert (H : -1 * j = 0 - j) by lia.
    unfold eval_int_arith. rewrite H. reflexivity.
  - assert (H : j * -1 = 0 - j) by lia.
    unfold eval_int_arith. rewrite H. reflexivity.
  - assert (H : Z.quot j (-1) = 0 - j).
    { replace (-1) with (Z.opp 1) by reflexivity.
      rewrite Z.quot_opp_r by discriminate.
      rewrite Z.quot_1_r. lia. }
    unfold eval_int_arith, reading.
    change (-1 =? 0) with false. cbv beta iota.
    rewrite H. reflexivity.
  - unfold eval_int_arith, eval_unary_int_arith.
    rewrite Z.lxor_m1_l. reflexivity.
  - unfold eval_int_arith, eval_unary_int_arith.
    rewrite Z.lxor_m1_r. reflexivity.
Qed.

(* ======================================================================== *)
(* The run of the two primitives                                            *)
(* ======================================================================== *)

(* A tagged immediate in range is an integer of its kind. *)
Lemma int_of_value_tagged (i : Z) :
  in_range tagged_width i = true ->
  int_of_value Standard_tagged_immediate (Value_const (Tagged_immediate i))
  = Some i.
Proof.
  unfold tagged_width. intros Hrange. cbn [int_of_value].
  rewrite Hrange. reflexivity.
Qed.

(* The binary arithmetic on two tagged immediates in range has the value
   of the operation. *)
Lemma eval_prim_int_arith_tagged (statics : static_env)
    (op : binary_int_arith_op) (a b r : Z) :
  in_range tagged_width a = true ->
  in_range tagged_width b = true ->
  eval_int_arith tagged_width op a b = Some r ->
  eval_prim statics (Binary (Int_arith Standard_tagged_immediate op))
    [Value_const (Tagged_immediate a); Value_const (Tagged_immediate b)]
  = Some (Value_const (Tagged_immediate r)).
Proof.
  intros Ha Hb Hr. cbn [eval_prim eval_binary_primitive].
  rewrite (int_of_value_tagged a Ha), (int_of_value_tagged b Hb).
  cbv beta iota. unfold tagged_width in Hr. rewrite Hr. reflexivity.
Qed.

(* The unary arithmetic on a tagged immediate in range has the value of
   the operation. *)
Lemma eval_prim_unary_int_arith_tagged (statics : static_env)
    (op : unary_int_arith_op) (a : Z) :
  in_range tagged_width a = true ->
  eval_prim statics (Unary (Unary_int_arith Standard_tagged_immediate op))
    [Value_const (Tagged_immediate a)]
  = Some
      (Value_const
         (Tagged_immediate
            (eval_unary_int_arith Standard_tagged_immediate op a))).
Proof.
  intros Ha. cbn [eval_prim eval_unary_primitive].
  rewrite (int_of_value_tagged a Ha). reflexivity.
Qed.

(* A primitive that reads no cell, on arguments none of whose values is
   a location, runs to the value that [eval_prim] gives it, and the heap
   and the record are as they came. *)
Lemma exec_named_prim_no_location (statics : static_env) (hp : heap)
    (rd : read_record) (vars : env) (p : prim) (args : list simple)
    (vs : list value) (v : value) :
  prim_reads_heap p = false ->
  eval_simples vars args = Some vs ->
  (∀ l : location, Value_location l ∉ vs) ->
  eval_prim statics p vs = Some v ->
  exec_named statics hp rd vars (Prim p args) = Some (v, hp, rd).
Proof.
  intros Hreads Hvs Hnone Hprim.
  apply (eval_named_exec_named statics hp rd vars p args vs v Hreads Hvs).
  - intros l Hin. destruct (Hnone l Hin).
  - rewrite eval_named_prim, Hvs. exact Hprim.
Qed.

(* The negation of an argument that is a tagged immediate in range. *)
Lemma exec_negation_of (statics : static_env) (hp : heap) (rd : read_record)
    (vars : env) (arg : simple) (i r : Z) :
  eval_simple vars arg = Some (Value_const (Tagged_immediate i)) ->
  in_range tagged_width i = true ->
  eval_int_arith tagged_width Sub 0 i = Some r ->
  exec_named statics hp rd vars (negation_of arg)
  = Some (Value_const (Tagged_immediate r), hp, rd).
Proof.
  intros Harg Hrange Hsub. unfold negation_of.
  apply (exec_named_prim_no_location statics hp rd vars _ _
           [Value_const (Tagged_immediate 0);
            Value_const (Tagged_immediate i)]).
  - reflexivity.
  - simpl. rewrite Harg. reflexivity.
  - intros l [Hl | [Hl | []]]; discriminate Hl.
  - apply eval_prim_int_arith_tagged;
      [ reflexivity | exact Hrange | exact Hsub ].
Qed.

(* The complement of an argument that is a tagged immediate in range. *)
Lemma exec_complement_of (statics : static_env) (hp : heap)
    (rd : read_record) (vars : env) (arg : simple) (i : Z) :
  eval_simple vars arg = Some (Value_const (Tagged_immediate i)) ->
  in_range tagged_width i = true ->
  exec_named statics hp rd vars (complement_of arg)
  = Some
      (Value_const
         (Tagged_immediate
            (eval_unary_int_arith Standard_tagged_immediate Not i)),
       hp, rd).
Proof.
  intros Harg Hrange. unfold complement_of.
  apply (exec_named_prim_no_location statics hp rd vars _ _
           [Value_const (Tagged_immediate i)]).
  - reflexivity.
  - simpl. rewrite Harg. reflexivity.
  - intros l [Hl | []]. discriminate Hl.
  - apply eval_prim_unary_int_arith_tagged. exact Hrange.
Qed.

(* ======================================================================== *)
(* The four conclusions                                                     *)
(* ======================================================================== *)

Theorem let_int_arith_tagged_prim : let_int_arith_tagged_prim_statement.
Proof.
  intros tenv x declared op arg1 arg2 ty1 ty2 body Hty1 Hty2 Hwf1 Hwf2
    arith results.
  (* The [Let] of the operation refines the [Let] of a defining
     expression that runs to the value of the operation wherever the
     operation has one. *)
  assert (Hstep :
    ∀ d' : named,
      (∀ (statics : static_env) (hp : heap) (rd : read_record) (vars : env)
         (i1 i2 r : Z),
        possible_tagged_immediate tenv ty1 i1 ->
        possible_tagged_immediate tenv ty2 i2 ->
        eval_simple vars arg1 = Some (Value_const (Tagged_immediate i1)) ->
        eval_simple vars arg2 = Some (Value_const (Tagged_immediate i2)) ->
        eval_int_arith tagged_width op i1 i2 = Some r ->
        exec_named statics hp rd vars d'
        = Some (Value_const (Tagged_immediate r), hp, rd)) ->
      expr_refines_under tenv (Let x declared arith body)
        (Let x declared d' body)).
  { intros d' Hd' vars conts statics hp rd Hsat.
    apply let_refines_step_forward.
    - intros v hp' rd' Hexec.
      destruct (exec_named_pure statics hp hp' rd rd' vars arith v eq_refl
                  Hexec) as (Heval & -> & ->).
      destruct (int_arith_tagged_possible tenv statics vars op arg1 arg2
                  ty1 ty2 v Hsat Hty1 Hty2 Hwf1 Hwf2 Heval)
        as [i1 [i2 [r [Hi1 [Hi2 [Hv1 [Hv2 [Hop ->]]]]]]]].
      exact (Hd' statics hp rd vars i1 i2 r Hi1 Hi2 Hv1 Hv2 Hop).
    - intros v hp' rd' _ _. apply refines_refl. }
  split; [ | split; [ | split ] ].
  - intros Hresults. apply Hstep.
    intros statics hp rd vars i1 i2 r Hi1 Hi2 Hv1 Hv2 Hop.
    exact (exec_negation_of statics hp rd vars arg2 i2 r Hv2 (proj1 Hi2)
             (Hresults i1 i2 Hi1 Hi2 r Hop)).
  - intros Hresults. apply Hstep.
    intros statics hp rd vars i1 i2 r Hi1 Hi2 Hv1 Hv2 Hop.
    exact (exec_negation_of statics hp rd vars arg1 i1 r Hv1 (proj1 Hi1)
             (Hresults i1 i2 Hi1 Hi2 r Hop)).
  - intros Hresults. apply Hstep.
    intros statics hp rd vars i1 i2 r Hi1 Hi2 Hv1 Hv2 Hop.
    rewrite (Hresults i1 i2 Hi1 Hi2 r Hop).
    exact (exec_complement_of statics hp rd vars arg2 i2 Hv2 (proj1 Hi2)).
  - intros Hresults. apply Hstep.
    intros statics hp rd vars i1 i2 r Hi1 Hi2 Hv1 Hv2 Hop.
    rewrite (Hresults i1 i2 Hi1 Hi2 r Hop).
    exact (exec_complement_of statics hp rd vars arg1 i1 Hv1 (proj1 Hi1)).
Qed.
