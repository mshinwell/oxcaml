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

(* The proof of the statement of SimplifyApplyContDropSpec.v. Nothing
   here needs review but that the theorem has the statement of its name.
   Nothing is assumed in this file: the readings, the groups of contracts
   and the premises of the statement are premises of the theorem. The
   rules of the monad that it uses are in SimplifyApplyContProofs.v, and
   the rebuildings of an application that stays or is unreachable in
   SimplifyApplyContUpProofs.v. *)

From Stdlib Require Import ZArith List Setoid.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaValueSpec
  FlambdaSemanticsSpec FlambdaSemanticsLawsProofs FlambdaExitWorldSpec
  FlambdaBindersSpec FlambdaUnusedParamsSpec.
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
  SimplifyExprRewriteContractsSpec SimplifyApplyContDropSpec
  FlambdaModelExitsSpec FlambdaModelExitsProofs SimplifyApplyContProofs
  SimplifyApplyContUpProofs.
Import ListNotations.

(* The mask relates the usages of the rewrite to the booleans. *)
Definition usage_bool (u : SimplifyPort.Apply_cont_rewrite.used) (b : bool)
    : Prop :=
  (u = SimplifyPort.Apply_cont_rewrite.Used /\ b = true)
  \/ (u = SimplifyPort.Apply_cont_rewrite.Unused /\ b = false).

Lemma Forall2_keep {A B : Type} (P : A -> B -> Prop) (mask : list bool) :
  forall (l1 : list A) (l2 : list B),
    Forall2 P l1 l2 -> Forall2 P (keep mask l1) (keep mask l2).
Proof.
  induction mask as [ | [ | ] mask IH]; intros l1 l2 H;
    destruct H as [ | a b l1 l2 Hab H]; cbn; try constructor; auto.
Qed.

(* [partition_used] of a mask: no invariant argument, and the arguments
   kept. *)
Lemma partition_mask {A : Type} :
  forall (args : list A) (usage : list SimplifyPort.Apply_cont_rewrite.used)
    (mask : list bool),
    Forall2 usage_bool usage mask ->
    if_returns (SimplifyPort.Apply_cont_rewrite.partition_used args usage)
      (fun p => p = ([], keep mask args)).
Proof.
  induction args as [ | a args IH]; intros usage mask Hm;
    destruct Hm as [ | u b usage mask Hub Hm].
  - cbn. m_ret. reflexivity.
  - cbn. destruct Hub as [[-> ->] | [-> ->]]; apply if_returns_never;
      intros n s r s'; apply fatal_error_never_returns.
  - cbn. apply if_returns_never. intros n s r s'.
    apply fatal_error_never_returns.
  - cbn. destruct Hub as [[-> ->] | [-> ->]].
    + eapply if_returns_bind; [exact (IH usage mask Hm) | ].
      intros p ->. m_ret. reflexivity.
    + exact (IH usage mask Hm).
Qed.

(* The extra arguments of a use, for a rewrite that reads as a mask:
   the empty list, whether none is recorded or the empty list is. *)
Lemma extra_args_none (R : readings) (X : expr_readings)
    (W : rewrite_readings) :
  rewrites R X W ->
  forall (rw : SimplifyPort.decl.Apply_cont_rewrite.t) (mask : list bool)
    (id : SimplifyPort.decl.Apply_cont_rewrite_id.t),
    rewrite_reads W rw mask ->
    if_returns
      (SimplifyPort.Apply_cont_rewrite.extra_args_list (acr_text W rw) id)
      (fun r => r = SimplifyPort.decl.Or_invalid.Ok []).
Proof.
  intros RW rw mask id (Hextra & Hargs & _).
  unfold SimplifyPort.Apply_cont_rewrite.extra_args_list.
  apply if_returns_try_with.
  - destruct (Hargs id) as [Hn | Hs].
    + eapply if_returns_weaken; [exact (rid_find_none R X W RW _ _ id Hn) | ].
      intros a [].
    + exact (rid_find_some R X W RW _ _ id _ Hs).
  - intros p. rewrite Hextra. m_ret. reflexivity.
Qed.

(* [make_rewrite] of a rewrite that reads as a mask: no extra binding,
   and the arguments kept. *)
Lemma make_rewrite_mask (R : readings) (X : expr_readings)
    (W : rewrite_readings) :
  rewrites R X W ->
  forall (rw : SimplifyPort.decl.Apply_cont_rewrite.t) (mask : list bool)
    (mw : SimplifyPort.decl.Target_system.Machine_width.t)
    (id : SimplifyPort.decl.Apply_cont_rewrite_id.t)
    (args : list SimplifyPort.decl.Simple.t),
    rewrite_reads W rw mask ->
    if_returns
      (SimplifyPort.decl.Apply_cont_rewrite.make_rewrite rw mw
         SimplifyPort.decl.Apply_cont_rewrite.Apply_cont id args)
      (fun r => r = SimplifyPort.decl.Or_invalid.Ok ([], keep mask args)).
Proof.
  intros RW rw mask mw id args Hrw.
  refine (rat_if_returns _ _ _
            (fun r => r = SimplifyPort.decl.Or_invalid.Ok ([], keep mask args))
            (text_acr_make_rewrite R X W RW rw mw id args) _).
  pose proof Hrw as (Hextra & _ & Hmask).
  unfold SimplifyPort.Apply_cont_rewrite.make_rewrite.
  eapply if_returns_bind; [exact (partition_mask args _ mask Hmask) | ].
  intros p ->. cbv beta iota.
  eapply if_returns_bind;
    [exact (extra_args_none R X W RW rw mask id Hrw) | ].
  intros r ->. cbv beta iota. rewrite Hextra.
  eapply if_returns_bind; [apply (list_fold_left2_nil R X W RW) | ].
  intros b ->. cbv beta iota.
  eapply if_returns_bind; [apply (list_rev_nil R X W RW) | ]. intros l ->.
  eapply if_returns_bind; [apply (list_rev_append_nil R X W RW) | ].
  intros l' ->. m_ret. rewrite app_nil_r. reflexivity.
Qed.

(* [EB.rewrite_apply_cont] of a rewrite that reads as a mask, for an
   [Apply_cont] without a trap action whose continuation has no
   shortcut: the [Apply_cont] with the arguments kept. *)
Lemma eb_rewrite_mask (R : readings) (X : expr_readings) (U : up_readings)
    (W : rewrite_readings) :
  cmaps X -> up_texts X -> up_terms R X U -> rewrites R X W ->
  forall (uacc : SimplifyPort.decl.Upwards_acc.t)
    (rw : SimplifyPort.decl.Apply_cont_rewrite.t) (mask : list bool)
    (id : SimplifyPort.decl.Apply_cont_rewrite_id.t)
    (ac : SimplifyPort.decl.Apply_cont_expr.t)
    (k : SimplifyPort.decl.Continuation.t)
    (args : list SimplifyPort.decl.Simple.t),
    rewrite_reads W rw mask ->
    ac_parts X ac = (k, args, None) ->
    shortcut_of X uacc k = None ->
    if_returns
      (SimplifyPort.decl.Expr_builder.rewrite_apply_cont uacc rw id ac)
      (fun r =>
         exists ac' : SimplifyPort.decl.Apply_cont_expr.t,
           r = SimplifyPort.decl.Expr_builder.Apply_cont ac'
           /\ ac_parts X ac' = (k, keep mask args, None)).
Proof.
  intros C T TM RW uacc rw mask id ac k args Hrw Hp Hsc.
  eapply if_returns_weaken.
  { refine (rat_if_returns _ _ _
              (fun r =>
                 exists ac' : SimplifyPort.decl.Apply_cont_expr.t,
                   r = SimplifyPort.Expr_builder.Apply_cont ac'
                   /\ ac_parts X ac' = (k, keep mask args, None))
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
    eapply if_returns_bind.
    { unfold SimplifyPort.Expr_builder.apply_continuation_shortcuts.
      repeat m_assoc.
      eapply if_returns_bind;
        [exact (rat_ret _ _ _ (ac_import_continuation R X U TM ac1)) | ].
      intros c Hc. cbv beta in Hc. rewrite Hac1 in Hc. cbn in Hc. subst c.
      repeat m_assoc.
      eapply if_returns_bind.
      { refine (rat_if_returns _ _ _ (fun o => o = None)
                  (text_ue_find_continuation_shortcut X T _ k) _).
        unfold SimplifyPort.env.Upwards_env.find_continuation_shortcut.
        eapply if_returns_bind;
          [exact (rat_ret _ _ _ (cmap_find_or_null R X U TM _ k _)) | ].
        intros o Ho. cbv beta in Ho. unfold shortcut_of, ue_of in Hsc.
        rewrite Hsc in Ho. subst o. cbn. m_ret. reflexivity. }
      intros o Ho. cbv beta in Ho. subst o. cbv iota. m_pure.
      apply (if_returns_ret _ (fun a => a = ac1)). reflexivity. }
    intros ac2 ->. cbv iota. m_ret. exists ac1. split; [reflexivity | ].
    exact Hac1. }
  intros r (ac' & Hr & Hac'). exists ac'. split; [ | exact Hac'].
  destruct r; cbn in Hr; try discriminate. injection Hr as ->. reflexivity.
Qed.

Theorem rebuild_apply_cont_dropping : rebuild_apply_cont_dropping_statement.
Proof.
  intros R X U W C A T TM RW good tenv after mask names ac_m ac args id uacc
    after_rebuild Q Hdesc Htrap Hspec Hcase Hanswers Hnames Hafter.
  destruct Hdesc as [Hac (args_m' & Hargs & Hcan)].
  unfold apply_cont_reads in Hac.
  destruct (ac_parts X ac) as [[cont args0] trap] eqn:Hp.
  cbn [fst snd] in Hspec, Hcase.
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
  assert (Hrw : rewrite_mask X W uacc cont mask
                /\ shortcut_of X uacc cont = None).
  { destruct Hcase as [(H1 & H2 & _) | (H1 & H2 & _)]; auto. }
  destruct Hrw as [(rw & Hrw & Hrwr) Hsc].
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
    [exact (eb_rewrite_mask R X U W C T TM RW uacc rw mask id ac2 cont args
              Hrwr Hac2 Hsc) | ].
  intros r (t & -> & Hac3). cbv beta iota.
  set (ac_m2 := Apply_cont_expr (ac_continuation ac_m) (keep mask args_m')
                  (ac_trap_action ac_m)).
  set (ac_k := Apply_cont_expr (ac_continuation ac_m)
                 (keep mask (ac_args ac_m)) (ac_trap_action ac_m)).
  assert (Hreads2 : apply_cont_reads R X t ac_m2).
  { unfold apply_cont_reads. rewrite Hac3. cbn. rewrite Htrap.
    split; [exact Hk | split; [exact (Forall2_keep _ mask _ _ Hargs) | ]].
    exact I. }
  assert (Hcan' : Forall2 (canonical_in_terms tenv) (ac_args ac_k)
                    (keep mask args_m')).
  { exact (Forall2_keep _ mask _ _ Hcan). }
  assert (Hdrop : forall e' : expr,
             rebuilt_under good tenv after (Apply_cont ac_k) e' ->
             rebuilt_under good tenv
               (answers_dropping (ac_continuation ac_m) (Some mask) after)
               (Apply_cont ac_m) e').
  { intros e' H. exact (apply_cont_dropping_rebuilt good tenv after ac_m
                          (Some mask) e' H). }
  eapply (if_returns_bind _ _
            (fun tr =>
               match tr with
               | T3 re cm no =>
                 exists e' : expr,
                   rebuilt_reads X re e'
                   /\ rebuilt_under good tenv
                        (answers_dropping (ac_continuation ac_m) (Some mask)
                           after)
                        (Apply_cont ac_m) e'
                   /\ names_read U no (free_variables_of_expr e')
               end)).
  { repeat m_assoc.
    eapply if_returns_bind;
      [exact (rat_ret _ _ _ (ac_get_continuation X A t)) | ].
    intros c Hc. cbv beta in Hc. rewrite Hac3 in Hc. cbn in Hc. subst c.
    destruct (cont_in_env X uacc cont) as [cie | ] eqn:Ecie;
      [ | destruct Hcase as [(_ & _ & H) | (_ & _ & H)];
          rewrite Ecie in H; contradiction].
    eapply if_returns_bind.
    { refine (rat_if_returns _ _ _ (fun c => c = cie)
                (text_ue_find_continuation X T _ cont) _).
      unfold SimplifyPort.env.Upwards_env.find_continuation.
      refine (if_returns_match_exn _ _ _ _ (fun c => c = cie) _ _ _ _).
      - exact (rat_ret _ _ _ (cmap_find_found R X U TM _ cont _ cie Ecie)).
      - intros u. apply if_returns_never. intros n s a s'.
        apply fatal_errorf_args_never_returns.
      - intros a Ha. m_ret. exact Ha. }
    intros c Hc. cbv beta in Hc. subst c.
    destruct Hcase as [Hstays | Hunr].
    - pose proof Hstays as (_ & _ & Hcie). rewrite Ecie in Hcie.
      assert (Hsame : forall (vars : env) (w : exit_world) (o : ending),
                 exit_cont w = ac_continuation ac_k ->
                 (after vars w o <-> o = Leaves w)).
      { intros vars w o Hw. cbn in Hw. rewrite <- Hk in Hw.
        exact (proj1 (Hanswers vars w o Hw) Hstays). }
      destruct cie; try contradiction; cbv iota;
        m_any is_cold'; m_with (ac_free_names R X U TM t ac_m2 Hreads2)
          as no Hno; m_any size; m_any cm;
        m_with (re_create_apply_cont R X U TM is_cold' t ac_m2 Hreads2)
          as re Hre;
        m_ret; exists (Apply_cont ac_m2);
        (split; [exact Hre | split; [ | exact Hno]]);
        exact (Hdrop _ (rebuilt_stays good tenv after ac_k
                          (keep mask args_m') Hcan' Hsame)).
    - pose proof Hunr as (_ & _ & Hcie). rewrite Ecie in Hcie.
      assert (Hfail : forall (vars : env) (w : exit_world) (o : ending),
                 exit_cont w = ac_continuation ac_k ->
                 (after vars w o <-> o = Fails)).
      { intros vars w o Hw. cbn in Hw. rewrite <- Hk in Hw.
        exact (proj2 (Hanswers vars w o Hw) Hunr). }
      destruct cie; try contradiction; cbv iota.
      m_with (re_create_invalid R X U TM
                (SimplifyPort.decl.Flambda.Invalid
                   .Apply_cont_of_unreachable_continuation cont)) as re Hre.
      m_ret. exists Invalid. split; [exact Hre | split].
      + exact (Hdrop _ (rebuilt_unreachable good tenv after ac_k Hfail)).
      + intros x. rewrite (names_empty R X U TM). reflexivity. }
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
