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


(* The proof of the statement of SimplifyApplyContDropInlineSpec.v.
   Nothing here needs review but that the theorem has the statement of
   its name. Nothing is assumed in this file: the readings, the groups
   of contracts and the premises of the statement are premises of the
   theorem. It adapts the proof of SimplifyApplyContInlineProofs.v and
   uses its lemmas and those of SimplifyApplyContDropProofs.v. *)

From Stdlib Require Import ZArith List Setoid Bool.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaValueSpec FlambdaSemanticsSpec FlambdaSemanticsLawsProofs
  FlambdaExitWorldSpec FlambdaBindersSpec FlambdaMapSpec FlambdaNominalSpec
  FlambdaUnusedParamsSpec.
From OxCamlFlambda2 Require FlambdaApplySpec.
From OxCamlFlambda2Types Require Import FlambdaTypingEnv FlambdaTypingEnvSpec
  FlambdaTypingEnvRefinementSpec FlambdaTypingEnvRefinementProofs.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.Simplify_apply_cont_expr SimplifyPort.Expr_builder.
Require SimplifyPort.env.Downwards_acc SimplifyPort.env.Upwards_acc
  SimplifyPort.env.Upwards_env.
From SimplifyPortAgainstModel Require Import FlambdaPortIntArithInvalidSpec
  FlambdaPortIntArithInvalidProofs SimplifyContractsSpec SimplifyTactics
  SimplifyExprReadingsSpec SimplifyExprContractsSpec
  SimplifyExprUpReadingsSpec SimplifyExprUpContractsSpec
  SimplifyExprInlineReadingsSpec SimplifyExprInlineContractsSpec
  SimplifyApplyContDropInlineSpec SimplifyApplyContInlineProofs
  SimplifyApplyContDropProofs SimplifyExprRewriteReadingsSpec
  SimplifyExprRewriteContractsSpec FlambdaModelParamsDroppedSpec
  FlambdaPortIntArithOtherSideResultSpec
  FlambdaModelExitsSpec FlambdaModelExitsProofs SimplifyApplyContProofs.
Import ListNotations.

Theorem rebuild_ac_dropped_inlined : rebuild_ac_dropped_inlined_statement.
Proof.
  intros R X U I W C A T TM IT IM CS SE RW good good' tenv target_env after
    mask0 params metadata handler handler' names ac_m ac args id uacc
    after_rebuild Q Hdesc Htrap Hspec Hsc Hrw0 Hinl Hreb Hdist Hcap Hstarts
    Hstable Hhandler Hnames Hafter.
  destruct Hdesc as [Hac (args_m' & Hargs & Hcan)].
  unfold apply_cont_reads in Hac.
  destruct (ac_parts X ac) as [[cont args0] trap] eqn:Hp.
  cbn [fst snd] in Hspec, Hsc, Hrw0, Hinl.
  destruct Hrw0 as (rw & Hrw & Hrwr).
  destruct Hac as (Hk & Hargs0 & Htr).
  rewrite Htrap in Htr. destruct trap as [t | ]; [destruct t; contradiction | ].
  destruct Hinl as (bp & hre & fno & hcm & Ecie & Hpar & Hkinds & Hhre & Hfno).
  unfold SimplifyPort.Simplify_apply_cont_expr.rebuild_apply_cont.
  eapply if_returns_bind; [exact (rat_ret _ _ _ (text_ua_uenv X T uacc)) | ].
  intros uenv Hu. cbv beta in Hu. subst uenv.
  repeat m_assoc.
  eapply if_returns_bind;
    [exact (rat_ret _ _ _ (ac_get_continuation X A ac)) | ].
  intros c Hc. cbv beta in Hc. rewrite Hp in Hc. cbn in Hc. subst c.
  eapply if_returns_bind.
  { refine (if_returns_match_exn _ _ _ _ (fun _ => False) _ _ _ _).
    - eapply if_returns_bind;
        [exact (rat_if_returns _ _ _ _ (text_ua_specialization_map X T uacc)
                  (rat_ret _ _ _ (text_da_specialization_map X T _))) | ].
      intros m Hm. cbv beta in Hm. subst m.
      exact (callsite_find_none R X U TM _ cont id Hspec).
    - intros u. apply (if_returns_ret _ (fun p => p = (cont, ac))).
      reflexivity.
    - intros a []. }
  intros p Hp'. cbv beta in Hp'. subst p. cbv beta iota.
  repeat m_assoc. m_any tmp. m_any is_cold.
  eapply if_returns_bind; [exact (ac_update_args R X U TM ac args) | ].
  intros ac1 Hac1. rewrite Hp in Hac1. cbn in Hac1.
  eapply if_returns_bind;
    [exact (rat_if_returns _ _ _ _ (text_ue_find_apply_cont_rewrite X T _ cont)
              (rat_ret _ _ _ (cmap_find_opt X C _ cont _))) | ].
  intros r Hr. cbv beta in Hr. unfold rewrite_of, ue_of in Hrw.
  rewrite Hrw in Hr. subst r.
  repeat m_assoc.
  eapply if_returns_bind;
    [exact (clear_demoted_no_trap R X U TM uacc ac1
              (f_equal snd Hac1)) | ].
  intros ac2 Hac2. rewrite Hac1 in Hac2. cbv iota.
  eapply if_returns_bind;
    [exact (eb_rewrite_mask R X U W C T TM RW uacc rw mask0 id ac2 cont args
              Hrwr Hac2 Hsc) | ].
  intros r (t & -> & Hac3). cbv beta iota.
  pose proof (Forall2_keep _ mask0 _ _ Hargs) as Hargs'.
  set (mask := own_mask params (keep mask0 args_m')).
  set (e0 := FlambdaApplySpec.let_params (keep mask params)
               (keep mask (hm_params_kinds metadata))
               (keep mask (keep mask0 args_m')) handler').
  eapply (if_returns_bind _ _
            (fun tr =>
               match tr with
               | T3 re cm no =>
                 rebuilt_reads X re e0
                 /\ rebuilt_under good tenv
                      (answers_dropping (ac_continuation ac_m) (Some mask0)
                         (answers_through (ac_continuation ac_m) params
                            metadata handler after))
                      (Apply_cont ac_m) e0
                 /\ names_read U no (free_variables_of_expr e0)
               end)).
  { repeat m_assoc.
    eapply if_returns_bind;
      [exact (rat_ret _ _ _ (ac_get_continuation X A t)) | ].
    intros c Hc. cbv beta in Hc. rewrite Hac3 in Hc. cbn in Hc. subst c.
    eapply if_returns_bind.
    { refine (rat_if_returns _ _ _
                (fun c => c = SimplifyPort.decl.Continuation_in_env
                                .Linearly_used_and_inlinable bp hre fno hcm)
                (text_ue_find_continuation X T _ cont) _).
      unfold SimplifyPort.env.Upwards_env.find_continuation.
      refine (if_returns_match_exn _ _ _ _
                (fun c => c = SimplifyPort.decl.Continuation_in_env
                                .Linearly_used_and_inlinable bp hre fno hcm)
                _ _ _ _).
      - exact (rat_ret _ _ _ (cmap_find_found R X U TM _ cont _ _ Ecie)).
      - intros u. apply if_returns_never. intros n s a s'.
        apply fatal_errorf_args_never_returns.
      - intros a Ha. m_ret. exact Ha. }
    intros c Hc. cbv beta in Hc. subst c. cbv iota.
    eapply (if_returns_bind _ _ (fun h => rebuilt_reads X h handler')).
    { destruct is_cold.
      - exact (re_mark_as_cold R X U I IM hre handler' Hhre).
      - m_ret. exact Hhre. }
    intros hre' Hhre'.
    eapply if_returns_weaken.
    { exact (inline_core R X U I A T TM IT IM CS SE uacc bp hre' fno hcm t
               cont (keep mask0 args) params handler' (keep mask0 args_m')
               Hac3
               Hargs' Hpar Hhre' Hfno Hreb). }
    intros [e1 cm1 no1] (Hlen & He1 & Hn1).
    rewrite Hkinds in He1, Hn1. fold mask in He1, Hn1. fold e0 in He1, Hn1.
    split; [exact He1 | split; [ | exact Hn1]].
    assert (Has : Forall2 (simple_as good tenv) (ac_args ac_m) args_m').
    { clear - Hcan. induction Hcan; constructor;
        [apply simple_as_canonical; assumption | assumption]. }
    pose proof (Forall2_keep _ mask0 _ _ Has) as Has'.
    destruct ac_m as [k_m a_m t_m]. cbn [ac_continuation ac_args] in *.
    apply (apply_cont_dropping_rebuilt good tenv
             (answers_through k_m params metadata handler after)
             (Apply_cont_expr k_m a_m t_m) (Some mask0) e0).
    cbn [ac_continuation ac_args ac_trap_action keep_all_or].
    apply (apply_cont_inlined_id_rebuilt good good' tenv target_env after
             k_m params metadata handler handler' (keep mask0 a_m)
             (keep mask0 args_m') t_m mask Hstarts Hstable Hhandler Has'
             Hdist).
    - unfold mask. apply own_mask_length. exact Hlen.
    - intros x a Hin. left.
      exact (own_mask_dropped params (keep mask0 args_m') x a Hin).
    - exact (Hcap (keep mask0 args_m') Hargs'). }
  intros [re cm no] (Hre & Hreb' & Hno). cbv beta iota.
  repeat m_assoc.
  eapply if_returns_bind.
  { refine (rat_if_returns _ _ _
              (fun t' =>
                 SimplifyPort.env.Upwards_acc.uenv t'
                 = SimplifyPort.env.Upwards_acc.uenv (ua_text X uacc)
                 /\ SimplifyPort.env.Upwards_acc.creation_dacc t'
                    = SimplifyPort.env.Upwards_acc.creation_dacc
                        (ua_text X uacc)
                 /\ forall x : variable,
                      In x (names_of U
                              (SimplifyPort.env.Upwards_acc
                                 .name_occurrences t'))
                      <-> In x (names ++ free_variables_of_expr e0))
              (text_ua_add_free_names X T uacc no) _).
    unfold SimplifyPort.env.Upwards_acc.add_free_names.
    m_with (names_union R X U TM
              (SimplifyPort.env.Upwards_acc.name_occurrences (ua_text X uacc))
              no) as no' Hno'.
    m_ret. cbn. split; [reflexivity | split; [reflexivity | ]].
    unfold uacc_names, names_read in Hnames. unfold names_read in Hno.
    cbv beta in Hno'.
    intros x. rewrite Hno', in_app_iff, (Hnames x), (Hno x). reflexivity. }
  intros uacc1 (Hu1 & Hc1 & Hn1).
  eapply if_returns_bind.
  { refine (rat_if_returns _ _ _
              (fun t' =>
                 SimplifyPort.env.Upwards_acc.uenv t'
                 = SimplifyPort.env.Upwards_acc.uenv (ua_text X uacc1)
                 /\ SimplifyPort.env.Upwards_acc.creation_dacc t'
                    = SimplifyPort.env.Upwards_acc.creation_dacc
                        (ua_text X uacc1)
                 /\ SimplifyPort.env.Upwards_acc.name_occurrences t'
                    = SimplifyPort.env.Upwards_acc.name_occurrences
                        (ua_text X uacc1))
              (text_ua_add_cost_metrics X T cm uacc1) _).
    unfold SimplifyPort.env.Upwards_acc.add_cost_metrics.
    m_any cm'. m_ret. cbn. auto. }
  intros uacc2 (Hu2 & Hc2 & Hn2).
  apply (Hafter re uacc2 e0 Hre Hreb').
  - exists (keep mask0 args_m'). split; [exact Hargs' | reflexivity].
  - unfold ue_of. rewrite Hu2, Hu1. reflexivity.
  - rewrite Hc2, Hc1. reflexivity.
  - unfold uacc_names, names_read. rewrite Hn2. exact Hn1.
Qed.
