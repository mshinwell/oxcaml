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

(* The proof of the statement of SimplifyJoinPointsJoinNWaySpec.v.
   Nothing is assumed in this file: the readings, the groups of
   contracts and the premises of the statement are premises of the
   theorem. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlFlambda2 Require Import FlambdaModel.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar FlambdaTypingEnv
  FlambdaJoinEnv FlambdaJoinSpec.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.Join_points SimplifyPort.env.Downwards_env.
From SimplifyPort.decl Require Apply_cont_rewrite_id Bound_parameters
  Common_subexpression_elimination Continuation_extra_params_and_args
  Continuation_use_kind Downwards_env Flambda2_types Lifted_constant_state
  List Name_occurrences Option Or_invalid Scope Symbol.
From SimplifyPortAgainstModel Require Import FlambdaPortIntArithInvalidSpec
  FlambdaPortIntArithInvalidProofs FlambdaPortIntArithInvalidTermProofs
  SimplifyTactics SimplifyApplyContProofs SimplifyJoinEquationsProofs
  SimplifyJoinDefineProofs SimplifyJoinUseEnvProofs
  SimplifyJoinUnknownTypesProofs SimplifyJoinHandlerNoJoinSpec
  SimplifyJoinHandlerNoJoinProofs SimplifyJoinHandlerOneUseProofs
  SimplifyJoinPointsJoinSpec SimplifyJoinPointsJoinProofs
  SimplifyTypesJoinAnalysisSoundSpec SimplifyJoinPointsJoinNWaySpec
  SimplifyJoinHandlerOneUseContractsSpec.
Import ListNotations.

Module DEt := SimplifyPort.env.Downwards_env.

(* Two premises at the join call are one. *)
Lemma at_the_join_call_both
    (cut_after : option SimplifyPort.decl.Scope.t)
    (denv : SimplifyPort.decl.Downwards_env.t)
    (params' : SimplifyPort.decl.Bound_parameters.t)
    (lifted : SimplifyPort.decl.Lifted_constant_state.t)
    (extra : SimplifyPort.decl.Continuation_extra_params_and_args.t)
    (P Q : SimplifyPort.decl.Bound_parameters.t ->
           SimplifyPort.decl.Scope.t -> SimplifyPort.decl.Symbol.Set_.t ->
           Prop) :
  at_the_join_call cut_after denv params' lifted extra P ->
  at_the_join_call cut_after denv params' lifted extra Q ->
  at_the_join_call cut_after denv params' lifted extra
    (fun params2 cut consts => P params2 cut consts /\ Q params2 cut consts).
Proof.
  unfold at_the_join_call. intros HP HQ.
  m_weaken (if_returns_both _ _ _ HP HQ) as x1 [HP1 HQ1].
  m_weaken (if_returns_both _ _ _ HP1 HQ1) as x2 [HP2 HQ2].
  m_weaken (if_returns_both _ _ _ HP2 HQ2) as x3 [HP3 HQ3].
  m_weaken (if_returns_both _ _ _ HP3 HQ3) as x4 [HP4 HQ4].
  exact (if_returns_both _ _ _ HP4 HQ4).
Qed.

(* Where the analysis creates no variable, the function that adds the
   extra parameters from it adds none, and the typing environment
   reads as what it read as. *)
Lemma no_extra_params_from_analysis (R : readings) (X : expr_readings)
    (J : join_readings) (HP : parameters R X J) (HT : denv_texts X)
    (HF : folds) (HTE : typing_env_texts X) (HUD : use_denv_texts X)
    (denv : SimplifyPort.decl.Downwards_env.t)
    (a : SimplifyPort.decl.Flambda2_types.Join_analysis.t rewrite_id)
    (us :
       list
         (tuple3 SimplifyPort.decl.Flambda2_types.Typing_env.t rewrite_id
            SimplifyPort.decl.Continuation_use_kind.t))
    (target : Typing_env.t) :
  creates_no_variable a ->
  no_extra_params J
    SimplifyPort.decl.Continuation_extra_params_and_args.empty ->
  empty_extension_keeps R ->
  env_reads R (denv_typing_env X denv) target ->
  if_returns (SimplifyPort.Join_points.add_extra_params_from_join_analysis
                denv a us)
    (fun r =>
       snd r = SimplifyPort.decl.Continuation_extra_params_and_args.empty
       /\ env_reads R (denv_typing_env X (fst r)) target).
Proof.
  intros Hnone Hempty Hkeeps Hreads.
  unfold SimplifyPort.Join_points.add_extra_params_from_join_analysis.
  m_any handler_env. cbv zeta.
  eapply if_returns_bind; [apply Hnone | intros r Hr].
  cbv beta in Hr. subst r. cbv beta iota.
  m_with Hempty as extra_params Hnoparam. cbv beta in Hnoparam.
  m_with (define_no_parameter R X J HP HT HF true denv extra_params Hnoparam)
    as denv5 Hdenv5.
  cbv beta in Hdenv5.
  rewrite <- Hdenv5 in Hreads.
  eapply if_returns_bind;
    [ apply
        (via_text _ (de_text X) _
           (fun t' => env_reads R (DEt.typing_env t') target)
           (text_de_map_typing_env X HUD denv5 _))
    | intros denv6 Hread6; m_ret; split; [reflexivity | exact Hread6] ].
  unfold DEt.map_typing_env.
  m_with (Hkeeps _ target Hreads) as te' Hte'.
  unfold DEt.with_typing_env. m_ret. exact Hte'.
Qed.

Theorem join_points_join_n_way_correct : join_points_join_n_way_correct_statement.
Proof.
  intros R X J HP HT HF HL HM HTE HUD HPD HJ an_reads shown cut_after denv
    params' lifted use_envs extra Hextra Hok Hcse Hanswers Hcreated Hempty
    Hkeeps Hconcat.
  pose proof
    (at_the_join_call_both cut_after denv params' lifted extra _ _ Hanswers
       Hcreated) as Hjoin.
  clear Hanswers Hcreated.
  unfold cse_join_nothing in Hcse.
  destruct Hcse as (get_te & get_id & get_cse & Hgetters & Hcse).
  unfold at_the_join_call in Hjoin.
  unfold SimplifyPort.Join_points.join.
  m_with Hjoin as definition_scope Hjoin1.
  m_with Hjoin1 as consts Hjoin2.
  (* The join of the equations of common subexpressions. *)
  m_assoc.
  m_with
    (via_text _ (fun te => te) _ (fun te => te = denv_typing_env X denv)
       (text_de_typing_env X HTE denv) (if_returns_ret _ _ eq_refl))
    as te Hte.
  cbv beta in Hte. subst te.
  unfold seq. m_assoc. m_assoc. m_any scope. m_assoc. m_any same.
  m_any asserted.
  m_assoc. m_with Hcse as cse Hcse1. cbv beta in Hcse1.
  eapply if_returns_bind;
    [eapply (cse_join_getters HJ); [ | | | exact Hcse1]
    | intros cse_result Hnone].
  { intros [denv_use id kind] Hin.
    exact (proj1 (Hgetters denv_use id kind Hin)). }
  { intros [denv_use id kind] Hin n s.
    exact (proj1 (proj2 (Hgetters denv_use id kind Hin)) n s). }
  { intros [denv_use id kind] Hin.
    exact (proj2 (proj2 (Hgetters denv_use id kind Hin))). }
  cbv beta in Hnone. subst cse_result. cbv beta iota.
  m_pure.
  (* The extra parameters, which are none. *)
  m_with
    (no_extra_params_for_join R X J HP HT HF HL HM HTE HPD HJ denv use_envs
       extra Hextra Hok)
    as introduced Hintroduced.
  destruct introduced as [denv' tes]. cbn [fst snd] in Hintroduced.
  destruct Hintroduced as [Hdenv' Htes]. subst tes. cbv beta iota.
  m_pure.
  (* The join of typing environments. *)
  m_with Hjoin2 as cut Hjoin3.
  m_assoc. m_with Hjoin3 as extra_params Hjoin4.
  m_assoc. m_with Hjoin4 as params2 Hjoin5.
  destruct Hjoin5 as [Hanswer Hcreated].
  unfold join_call_answers_with_analysis in Hanswer.
  unfold no_variable_created in Hcreated.
  m_assoc.
  m_with
    (via_text _ (fun te => te) _ (fun te => te = denv_typing_env X denv')
       (text_de_typing_env X HTE denv') (if_returns_ret _ _ eq_refl))
    as te Hte.
  cbv beta in Hte. subst te. rewrite Hdenv'.
  m_with (if_returns_both _ _ _ Hanswer Hcreated) as answer [Hans Hnovar].
  destruct answer as [handler_te analysis]. cbn [fst snd] in Hans, Hnovar.
  destruct Hans as (a & analysis_m & target & Hsome & Hreads & Han & Hshown).
  subst analysis. specialize (Hnovar a eq_refl).
  cbv beta iota. m_pure.
  (* The answer, set as the typing environment. *)
  m_assoc.
  m_with
    (via_text _ (de_text X) _ (fun t' => DEt.typing_env t' = handler_te)
       (text_de_with_typing_env X HTE denv' handler_te)
       (with_typing_env_typing_env _ _))
    as denv4 Hte4.
  cbv beta in Hte4. m_pure.
  (* The extra parameters from the analysis, which are none. *)
  assert (Hread4 : env_reads R (denv_typing_env X denv4) target).
  { unfold denv_typing_env. rewrite Hte4. exact Hreads. }
  m_assoc.
  m_with
    (no_extra_params_from_analysis R X J HP HT HF HTE HUD denv4 a
       (use_tes X use_envs) target
       Hnovar Hempty Hkeeps Hread4)
    as added [Hadded Hread6].
  destruct added as [denv6 epa]. cbn [fst snd] in Hadded, Hread6.
  subst epa. cbv beta iota.
  m_assoc. m_with Hconcat as extra' Hextra'.
  cbv beta in Hextra'. subst extra'.
  m_pure. m_ret.
  split; [reflexivity | ].
  exists a, analysis_m, target.
  split; [reflexivity | ]. split; [exact Han | ].
  split; [exact Hread6 | exact Hshown].
Qed.
