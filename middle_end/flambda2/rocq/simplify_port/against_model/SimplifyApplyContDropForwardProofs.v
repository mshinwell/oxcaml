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


(* The proof of the statement of SimplifyApplyContDropForwardSpec.v.
   Nothing here needs review but that the theorem has the statement of
   its name. Nothing is assumed in this file: the readings, the groups
   of contracts and the premises of the statement are premises of the
   theorem. It adapts the proofs of SimplifyApplyContDropProofs.v and
   SimplifyApplyContForwardProofs.v, whose lemmas it uses. *)

From Stdlib Require Import ZArith List Setoid.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaValueSpec
  FlambdaSemanticsSpec FlambdaSemanticsLawsProofs FlambdaExitWorldSpec
  FlambdaBindersSpec FlambdaUnusedParamsSpec FlambdaForwardSpec.
From OxCamlFlambda2Types Require Import FlambdaTypingEnv FlambdaTypingEnvSpec
  FlambdaTypingEnvRefinementSpec FlambdaTypingEnvRefinementProofs.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.Simplify_apply_cont_expr SimplifyPort.Expr_builder
  SimplifyPort.Apply_cont_rewrite.
Require SimplifyPort.env.Downwards_acc SimplifyPort.env.Upwards_acc
  SimplifyPort.env.Upwards_env.
From SimplifyPortAgainstModel Require Import FlambdaPortIntArithInvalidSpec
  FlambdaPortIntArithInvalidProofs SimplifyTactics SimplifyExprReadingsSpec
  SimplifyExprContractsSpec SimplifyExprUpReadingsSpec
  SimplifyExprUpContractsSpec SimplifyExprRewriteReadingsSpec
  SimplifyExprRewriteContractsSpec SimplifyApplyContDropForwardSpec
  FlambdaModelExitsSpec FlambdaModelExitsProofs SimplifyApplyContProofs
  SimplifyApplyContUpProofs SimplifyApplyContDropProofs.
Import ListNotations.

(* [EB.rewrite_apply_cont] of a rewrite that reads as a mask, for an
   [Apply_cont] without a trap action whose continuation has a shortcut
   that reads as [params] and [target]: the [Apply_cont] of [target],
   with the kept arguments put for the parameters. *)
Lemma eb_rewrite_mask_shortcut (R : readings) (X : expr_readings)
    (U : up_readings) (W : rewrite_readings) :
  cmaps X -> up_texts X -> up_terms R X U -> rewrites R X W ->
  forall (uacc : SimplifyPort.decl.Upwards_acc.t)
    (rw : SimplifyPort.decl.Apply_cont_rewrite.t) (mask : list bool)
    (id : SimplifyPort.decl.Apply_cont_rewrite_id.t)
    (ac : SimplifyPort.decl.Apply_cont_expr.t)
    (k : SimplifyPort.decl.Continuation.t)
    (args : list SimplifyPort.decl.Simple.t)
    (args_m : list simple) (sc : SimplifyPort.decl.Continuation_shortcut.t)
    (params : list variable) (target : apply_cont),
    rewrite_reads W rw mask ->
    ac_parts X ac = (k, args, None) ->
    Forall2 (simple_reads R) args args_m ->
    shortcut_of X uacc k = Some sc ->
    shortcut_reads R X W sc params target ->
    NoDup params ->
    if_returns
      (SimplifyPort.decl.Expr_builder.rewrite_apply_cont uacc rw id ac)
      (fun r =>
         exists (ac3 : SimplifyPort.decl.Apply_cont_expr.t)
           (k3 : SimplifyPort.decl.Continuation.t)
           (args3 : list SimplifyPort.decl.Simple.t),
           r = SimplifyPort.decl.Expr_builder.Apply_cont ac3
           /\ ac_parts X ac3 = (k3, args3, None)
           /\ cont_of X k3 = ac_continuation target
           /\ Forall2 (simple_reads R) args3
                (map (FlambdaForwardSpec.subst_simple params
                        (keep mask args_m))
                   (ac_args target))).
Proof.
  intros C T TM RW uacc rw mask id ac k args args_m sc params target Hrw Hp
    Hargs Hsc Hscr Hnodup.
  eapply if_returns_weaken.
  { refine (rat_if_returns _ _ _
              (fun r =>
                 exists (ac3 : SimplifyPort.decl.Apply_cont_expr.t)
                   (k3 : SimplifyPort.decl.Continuation.t)
                   (args3 : list SimplifyPort.decl.Simple.t),
                   r = SimplifyPort.Expr_builder.Apply_cont ac3
                   /\ ac_parts X ac3 = (k3, args3, None)
                   /\ cont_of X k3 = ac_continuation target
                   /\ Forall2 (simple_reads R) args3
                        (map (FlambdaForwardSpec.subst_simple params
                                (keep mask args_m))
                           (ac_args target)))
              (text_eb_rewrite_apply_cont R X W RW uacc rw id ac) _).
    unfold SimplifyPort.Expr_builder.rewrite_apply_cont,
      SimplifyPort.Expr_builder.rewrite_apply_cont0.
    eapply if_returns_bind;
      [exact (rat_ret _ _ _ (ac_import_args R X W RW ac)) | ].
    intros a Ha. cbv beta in Ha. rewrite Hp in Ha. cbn in Ha. subst a.
    repeat m_assoc. m_any u0. m_any mw.
    eapply if_returns_bind;
      [exact (make_rewrite_mask R X W RW rw mask mw id args Hrw) | ].
    intros r ->. cbv beta iota.
    eapply if_returns_bind;
      [exact (ac_import_update_args R X W RW ac (keep mask args)) | ].
    intros ac1 Hac1. rewrite Hp in Hac1. cbn in Hac1.
    repeat m_assoc.
    eapply if_returns_bind; [exact (rat_ret _ _ _ (text_ua_uenv X T uacc)) | ].
    intros uenv Hu. cbv beta in Hu. subst uenv.
    eapply (if_returns_bind _ _
              (fun a =>
                 exists (k3' : SimplifyPort.decl.Continuation.t)
                   (args3' : list SimplifyPort.decl.Simple.t),
                   ac_parts X a = (k3', args3', None)
                   /\ cont_of X k3' = ac_continuation target
                   /\ Forall2 (simple_reads R) args3'
                        (map (FlambdaForwardSpec.subst_simple params
                                (keep mask args_m))
                           (ac_args target)))).
    { unfold SimplifyPort.Expr_builder.apply_continuation_shortcuts.
      repeat m_assoc.
      eapply if_returns_bind;
        [exact (rat_ret _ _ _ (ac_import_continuation R X U TM ac1)) | ].
      intros c Hc. cbv beta in Hc. rewrite Hac1 in Hc. cbn in Hc. subst c.
      repeat m_assoc.
      eapply if_returns_bind.
      { refine (rat_if_returns _ _ _ (fun o => o = Some sc)
                  (text_ue_find_continuation_shortcut X T _ k) _).
        unfold SimplifyPort.env.Upwards_env.find_continuation_shortcut.
        eapply if_returns_bind;
          [exact (rat_ret _ _ _ (cmap_find_or_null R X U TM _ k _)) | ].
        intros o Ho. cbv beta in Ho. unfold shortcut_of, ue_of in Hsc.
        rewrite Hsc in Ho. subst o. cbn.
        repeat m_assoc. m_any t0. m_any u1. m_ret. reflexivity. }
      intros o Ho. cbv beta in Ho. subst o. cbv iota.
      repeat m_assoc.
      eapply if_returns_bind;
        [exact (rat_ret _ _ _ (ac_import_args R X W RW ac1)) | ].
      intros a Ha. cbv beta in Ha. rewrite Hac1 in Ha. cbn in Ha. subst a.
      eapply if_returns_bind;
        [exact (cs_apply R X W RW sc params target (keep mask args)
                  (keep mask args_m) Hscr Hnodup
                  (Forall2_keep _ mask _ _ Hargs)) | ].
      intros [k3 args3] [Hk3 Hargs3]. cbn [fst snd] in Hk3, Hargs3.
      cbv beta iota.
      eapply if_returns_weaken;
        [exact (ac_import_with_continuation_and_args R X W RW ac1 k3 args3)
        | ].
      intros ac3 Hac3. rewrite Hac1 in Hac3. cbn in Hac3.
      exists k3, args3. auto. }
    intros ac3 (k3 & args3 & Hac3 & Hk3 & Hargs3). cbv iota. m_ret.
    exists ac3, k3, args3. auto. }
  intros r (ac3 & k3 & args3 & Hr & Hac3 & Hk3 & Hargs3).
  exists ac3, k3, args3. split; [ | auto].
  destruct r; cbn in Hr; try discriminate. injection Hr as ->. reflexivity.
Qed.

Theorem rebuild_ac_dropped_forwarded : rebuild_ac_dropped_forwarded_statement.
Proof.
  intros R X U W C A T TM RW good tenv after mask params target names ac_m
    ac args id uacc after_rebuild Q Hdesc Htrap Hspec Hrw0 Hsc0 Hnodup Htst
    Hnames Hafter.
  destruct Hdesc as [Hac (args_m' & Hargs & Hcan)].
  unfold apply_cont_reads in Hac.
  destruct (ac_parts X ac) as [[cont args0] trap] eqn:Hp.
  cbn [fst snd] in Hspec, Hrw0, Hsc0.
  destruct Hac as (Hk & Hargs0 & Htr).
  rewrite Htrap in Htr. destruct trap as [t | ]; [destruct t; contradiction | ].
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
  destruct Hrw0 as (rw & Hrw & Hrwr).
  destruct Hsc0 as (sc & Hsc & Hscr).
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
    [exact (eb_rewrite_mask_shortcut R X U W C T TM RW uacc rw mask id ac2
              cont args args_m' sc params target Hrwr Hac2 Hargs Hsc Hscr
              Hnodup) | ].
  intros r (t & k3 & args3 & -> & Hac3 & Hk3 & Hargs3). cbv beta iota.
  set (ac_m2 := FlambdaForwardSpec.forwarded_keeping (ac_trap_action ac_m)
                  params (keep mask args_m') target).
  assert (Hreads2 : apply_cont_reads R X t ac_m2).
  { unfold apply_cont_reads. rewrite Hac3. cbn. rewrite Htrap.
    split; [exact Hk3 | split; [exact Hargs3 | exact I]]. }
  assert (Has : Forall2 (simple_as good tenv) (ac_args ac_m) args_m').
  { clear - Hcan. induction Hcan; constructor;
      [apply simple_as_canonical; assumption | assumption]. }
  pose proof (Forall2_keep _ mask _ _ Has) as Has'.
  eapply (if_returns_bind _ _
            (fun tr =>
               match tr with
               | T3 re cm no =>
                 exists e' : expr,
                   rebuilt_reads X re e'
                   /\ rebuilt_under good tenv
                        (answers_dropping (ac_continuation ac_m) (Some mask)
                           (answers_forwarded (ac_continuation ac_m) params
                              target after))
                        (Apply_cont ac_m) e'
                   /\ names_read U no (free_variables_of_expr e')
               end)).
  { repeat m_assoc.
    eapply if_returns_bind;
      [exact (rat_ret _ _ _ (ac_get_continuation X A t)) | ].
    intros c Hc. cbv beta in Hc. rewrite Hac3 in Hc. cbn in Hc. subst c.
    pose proof (Htst k3 Hk3) as Hst.
    destruct (cont_in_env X uacc k3) as [cie | ] eqn:Ecie;
      [ | contradiction].
    eapply if_returns_bind.
    { refine (rat_if_returns _ _ _ (fun c => c = cie)
                (text_ue_find_continuation X T _ k3) _).
      unfold SimplifyPort.env.Upwards_env.find_continuation.
      refine (if_returns_match_exn _ _ _ _ (fun c => c = cie) _ _ _ _).
      - exact (rat_ret _ _ _ (cmap_find_found R X U TM _ k3 _ cie Ecie)).
      - intros u. apply if_returns_never. intros n s a s'.
        apply fatal_errorf_args_never_returns.
      - intros a Ha. m_ret. exact Ha. }
    intros c Hc. cbv beta in Hc. subst c.
    destruct cie; try contradiction; cbv iota;
      m_any is_cold'; m_with (ac_free_names R X U TM t ac_m2 Hreads2)
        as no Hno; m_any size; m_any cm;
      m_with (re_create_apply_cont R X U TM is_cold' t ac_m2 Hreads2)
        as re Hre;
      m_ret; exists (Apply_cont ac_m2);
      (split; [exact Hre | split; [ | exact Hno]]);
      destruct ac_m as [k_m a_m t_m];
      exact (apply_cont_dropping_rebuilt good tenv
               (answers_forwarded k_m params target after)
               (Apply_cont_expr k_m a_m t_m) (Some mask) _
               (apply_cont_forwarded_rebuilt good tenv after k_m params
                  target (keep mask a_m) (keep mask args_m') t_m t_m Has')). }
  intros [re cm no] (e' & Hre & Hreb & Hno). cbv beta iota.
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
                      <-> In x (names ++ free_variables_of_expr e'))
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
  apply (Hafter re uacc2 e' Hre Hreb).
  - unfold ue_of. rewrite Hu2, Hu1. reflexivity.
  - rewrite Hc2, Hc1. reflexivity.
  - unfold uacc_names, names_read. rewrite Hn2. exact Hn1.
Qed.
