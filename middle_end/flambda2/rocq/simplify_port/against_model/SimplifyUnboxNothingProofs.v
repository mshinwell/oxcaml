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

(* The proofs of SimplifyUnboxNothingSpec.v. Nothing is assumed in this
   file: the readings and the contracts are premises of the theorems. *)

From Stdlib Require Import ZArith List.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.unboxing.Unbox_continuation_params.
From SimplifyPort.decl Require Apply_cont_rewrite_id Bound_parameters
  Build_unboxing_denv Continuation_extra_params_and_args Continuation_uses
  Downwards_env Flambda2_types List Profile Stdlib_ Target_system
  Unbox_continuation_params Unboxing_epa Unboxing_types Variable_.
From SimplifyPortAgainstModel Require Import FlambdaPortIntArithInvalidProofs
  SimplifyTactics SimplifyExprContractsSpec
  SimplifyJoinUnknownTypesContractsSpec SimplifyJoinDefineProofs
  SimplifyUnboxNothingSpec.
Import ListNotations.

Module UCPd := SimplifyPort.decl.Unbox_continuation_params.
Module UCPt := SimplifyPort.unboxing.Unbox_continuation_params.

(* The text's [fold_left3]: what holds of the start and is kept by each
   call holds of what it returns. *)
Lemma fold_left3_inv {A B C D : Type} (UR : unbox_readings)
    (HC : unbox_nothing_calls UR) (f : A -> B -> C -> D -> M A)
    (P : A -> Prop) :
  (forall (acc : A) (b : B) (c : C) (d : D),
     P acc -> if_returns (f acc b c d) P) ->
  forall (l1 : list B) (l2 : list C) (l3 : list D) (acc : A),
    P acc -> if_returns (UCPt.List_.fold_left3 f acc l1 l2 l3) P.
Proof.
  intros Hstep l1. induction l1 as [ | b l1 IH];
    intros [ | c l2] [ | d l3] acc Hacc; cbn [UCPt.List_.fold_left3];
    try exact (invalid_arg_never_returns UR HC _ _ _).
  - m_ret. exact Hacc.
  - m_with (Hstep acc b c d Hacc) as acc' Hacc'. exact (IH l2 l3 acc' Hacc').
Qed.

(* The second elements of the pairs of two lists of one length are the
   second list. *)
Lemma Forall_combine_snd {A B : Type} (Q : B -> Prop) :
  forall (l1 : list A) (l2 : list B),
    length l1 = length l2 ->
    Forall (fun p => Q (snd p)) (combine l1 l2) -> Forall Q l2.
Proof.
  induction l1 as [ | a l1 IH]; intros [ | b l2] Hlen H;
    try discriminate Hlen; [constructor | ].
  inversion H; subst. constructor; [assumption | ].
  apply IH; [injection Hlen; auto | assumption].
Qed.

(* The text of [make_decisions]. *)
Lemma make_decisions_text_nothing (UR : unbox_readings)
    (HC : unbox_nothing_calls UR) (c : UCPt.continuation_arg_types)
    (denv : SimplifyPort.decl.Downwards_env.t)
    (params : SimplifyPort.decl.Bound_parameters.t)
    (types : list SimplifyPort.decl.Flambda2_types.t) :
  if_returns (UCPt.make_decisions c denv params types)
    (fun answer => nothing_unboxed (snd answer) -> fst answer = denv).
Proof.
  unfold UCPt.make_decisions.
  apply (record_call_with_counters_returns UR HC).
  unfold UCPt.make_decisions_.
  m_any ps.
  apply if_returns_bind_any. intros [is_recursive arg_types].
  cbv zeta.
  eapply if_returns_bind;
    [ apply
        (fold_left3_inv UR HC _
           (fun acc =>
              match acc with
              | T5 _ denv' rev_decisions _ _ =>
                Forall
                  (fun d =>
                     exists r,
                       d = SimplifyPort.decl.Unboxing_types.Do_not_unbox r)
                  rev_decisions ->
                denv' = denv
              end))
    | ].
  { intros [nth denv' rev_decisions seen invalids] param param_type
      arg_type Hacc.
    m_any decision.
    apply if_returns_bind_any. intros [decision' invalids'].
    m_assoc. m_any v.
    m_with
      (denv_of_decision_not_unboxed UR HC denv' v decision')
      as denv'' Hdenv''.
    m_any seen'. m_ret.
    intros Hall. inversion Hall as [ | x l Hx Hrest]; subst.
    rewrite (Hdenv'' Hx). exact (Hacc Hrest). }
  { intros acc. cbv beta iota. constructor. }
  intros [nth denv' rev_decisions seen invalids] Hacc.
  m_assoc.
  m_with (list_rev_answers UR HC _ rev_decisions) as rd Hrd.
  cbv beta in Hrd. subst rd.
  m_with (list_combine_answers UR HC _ _ ps (rev rev_decisions))
    as decisions [Hlen Hdecisions].
  subst decisions. m_ret.
  cbn [fst snd]. unfold nothing_unboxed. cbn.
  intro Hall. apply Hacc.
  rewrite <- (rev_involutive rev_decisions). apply Forall_rev.
  exact (Forall_combine_snd _ ps (rev rev_decisions) Hlen Hall).
Qed.

Theorem make_decisions_nothing_unboxed_correct : make_decisions_nothing_unboxed_correct_statement.
Proof.
  intros UR HC c denv params types.
  apply
    (via_text _ _ _
       (fun answer => nothing_unboxed (snd answer) -> fst answer = denv)
       (text_make_decisions UR HC c denv params types)
       (make_decisions_text_nothing UR HC (arg_types_text c) denv params
          types)).
Qed.

Theorem compute_extra_params_nothing_unboxed_correct : compute_extra_params_nothing_unboxed_correct_statement.
Proof.
  intros UR HC HL machine_width d arg_types extra Hnothing.
  apply
    (via_text _ (fun e => e) _ (fun extra' => extra' = extra)
       (text_compute_extra_params_and_args UR HC machine_width d arg_types
          extra)).
  destruct (decisions_of UR d) as [decisions seen invalids] eqn:Hd.
  unfold nothing_unboxed in Hnothing.
  cbn in Hnothing.
  unfold UCPt.compute_extra_params_and_args. cbv beta iota.
  eapply if_returns_bind;
    [ apply
        (fold_left2_inv HL _ _ _ _ _ arg_types decisions
           (fun _ _ acc =>
              match acc with T3 _ e _ => e = extra end))
    | ].
  - reflexivity.
  - intros pa ra pb rb a [param decision] acc' Ha Hb _ Hacc'.
    destruct acc' as [nth e inv]. cbv beta iota in Hacc' |- *.
    assert (Hin : In (param, decision) decisions).
    { rewrite Hb. apply in_or_app. right. left. reflexivity. }
    rewrite Forall_forall in Hnothing.
    destruct (Hnothing _ Hin) as [r Hr]. cbn in Hr. subst decision.
    unfold UCPt.refine_decision_based_on_arg_types_at_uses.
    m_pure.
    m_with (add_extra_params_and_args_not_unboxed UR HC e inv r)
      as e' He'.
    m_ret. cbv beta in He'. rewrite He'. exact Hacc'.
  - intros [nth e inv] [_ He]. cbv beta iota in He |- *. m_ret. exact He.
Qed.
