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


(* The proofs of the statements of SimplifyApplyContUpCorrectSpec.v. The
   lemma [rebuild_apply_cont_up_acc] is the landed [rebuild_apply_cont_up]
   (SimplifyApplyContUpProofs.v), [rebuild_apply_cont_dropping_acc] the
   landed [rebuild_apply_cont_dropping] (SimplifyApplyContDropProofs.v),
   and [rebuild_ac_dropped_inlined_acc] the landed
   [rebuild_ac_dropped_inlined] (SimplifyApplyContDropInlineProofs.v),
   each with its statement and
   proof copied with [ac_acc_same] given to [after_rebuild]; the two
   for a rewrite that adds extra arguments are so copied in
   SimplifyApplyContExtraAccProofs.v. As their statements, they assume
   [re_create_apply_cont] of [up_terms]. This file follows no file of
   the compiler. *)

From SimplifyPortAgainstModel Require Import SimplifyExprCorrectProofs
  SimplifyApplyContCorrectProofs SimplifyApplyContUpCorrectSpec.
From SimplifyPortAgainstModel Require SimplifyLetContUpClausesSpec
  SimplifyLetContAnswersAtUseProofs SimplifyLetContAnswersUnchangedProofs
  SimplifyLetContAnswersExtraProofs.
From SimplifyPortAgainstModel Require Import SimplifyApplyContExtraAccProofs.
From SimplifyPortAgainstModel Require Import SimplifyExprGeneralChoiceSpec.
From SimplifyPortAgainstModel Require SimplifyExprGeneralChoiceProofs.
(* ======================================================================== *)
(* The way up: the names of the landed way up                               *)
(* ======================================================================== *)

From OxCamlFlambda2 Require Import FlambdaModel FlambdaValueSpec
  FlambdaSemanticsSpec FlambdaSemanticsProofs FlambdaExitWorldSpec
  FlambdaBindersSpec.
From OxCamlFlambda2Types Require Import FlambdaTypingEnv FlambdaTypingEnvSpec
  FlambdaTypingEnvRefinementSpec FlambdaTypingEnvRefinementProofs.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.Simplify_apply_cont_expr SimplifyPort.Expr_builder.
Require SimplifyPort.env.Downwards_acc SimplifyPort.env.Upwards_acc
  SimplifyPort.env.Upwards_env.
From SimplifyPortAgainstModel Require Import FlambdaPortIntArithInvalidSpec
  FlambdaPortIntArithInvalidProofs SimplifyTactics SimplifyExprReadingsSpec
  SimplifyExprContractsSpec SimplifyExprUpReadingsSpec
  SimplifyExprUpContractsSpec SimplifyApplyContUpSpec FlambdaModelExitsSpec
  FlambdaModelExitsProofs SimplifyApplyContProofs SimplifyApplyContUpProofs
  SimplifyExprUpRelationSpec SimplifyExprUpRelationProofs.
Import ListNotations.

(* THE TWO FIELDS THAT THE CHOICE'S [the_acc_ok] READS, the lifted
   constants and the result of the flow analysis, are those of the
   accumulator given. *)
Definition ac_acc_same (X : expr_readings)
    (uacc uacc' : SimplifyPort.decl.Upwards_acc.t) : Prop :=
  SimplifyPort.env.Upwards_acc.lifted_constants (ua_text X uacc')
  = SimplifyPort.env.Upwards_acc.lifted_constants (ua_text X uacc)
  /\ SimplifyPort.env.Upwards_acc.flow_result (ua_text X uacc')
     = SimplifyPort.env.Upwards_acc.flow_result (ua_text X uacc).

(* (U) OF SimplifyApplyContUpProofs.v, ITS STATEMENT AND PROOF COPIED,
   with [ac_acc_same] given to [after_rebuild]: the two accumulators that
   the text makes from the one given ([UA.add_free_names],
   [UA.add_cost_metrics]) keep the two fields. *)
Lemma rebuild_apply_cont_up_acc :
  forall (R : readings) (X : expr_readings) (U : up_readings),
    cmaps X -> apply_conts X -> up_texts X -> up_terms R X U ->
    forall (good : FlambdaTypingEnv.Typing_env.t ->
                   FlambdaValueSpec.static_env -> FlambdaSemanticsSpec.env ->
                   Prop)
      (tenv : FlambdaTypingEnv.Typing_env.t)
      (after : FlambdaModelExitsSpec.answers)
      (names : list FlambdaModel.variable) (ac_m : FlambdaModel.apply_cont)
      (ac : SimplifyPort.decl.Apply_cont_expr.t)
      (args : list SimplifyPort.decl.Simple.t)
      (id : SimplifyPort.decl.Apply_cont_rewrite_id.t)
      (uacc : SimplifyPort.decl.Upwards_acc.t)
      (after_rebuild : SimplifyPort.decl.Simplify_common.after_rebuild)
      (Q : SimplifyPort.decl.Rebuilt_expr.t * SimplifyPort.decl.Upwards_acc.t
           -> Prop),
      apply_cont_described R X tenv ac_m ac args ->
      FlambdaModel.ac_trap_action ac_m = None ->
      specialised_to X U uacc (fst (fst (ac_parts X ac))) id = None ->
      stays X uacc (fst (fst (ac_parts X ac)))
      \/ unreachable X uacc (fst (fst (ac_parts X ac))) ->
      uacc_answers X uacc after ->
      uacc_names X U uacc names ->
      (forall (re : SimplifyPort.decl.Rebuilt_expr.t)
         (uacc' : SimplifyPort.decl.Upwards_acc.t) (e' : FlambdaModel.expr),
         rebuilt_reads X re e' ->
         FlambdaModelExitsSpec.rebuilt_under good tenv after
           (FlambdaModel.Apply_cont ac_m) e' ->
         ue_of X uacc' = ue_of X uacc ->
         SimplifyPort.env.Upwards_acc.creation_dacc (ua_text X uacc')
         = SimplifyPort.env.Upwards_acc.creation_dacc (ua_text X uacc) ->
         uacc_names X U uacc'
           (names ++ FlambdaBindersSpec.free_variables_of_expr e') ->
         ac_acc_same X uacc uacc' ->
         if_returns (after_rebuild re uacc') Q) ->
      if_returns
        (SimplifyPort.Simplify_apply_cont_expr.rebuild_apply_cont args id ac
           uacc after_rebuild)
        Q.
Proof.
  intros R X U C A T TM good tenv after names ac_m ac args id uacc after_rebuild
    Q Hdesc Htrap Hspec Hcase Hanswers Hnames Hafter.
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
  assert (Hrw : rewrite_of X uacc cont = None
                /\ shortcut_of X uacc cont = None).
  { destruct Hcase as [(H1 & H2 & _) | (H1 & H2 & _)]; auto. }
  destruct Hrw as [Hrw Hsc].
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
  repeat m_assoc.
  eapply if_returns_bind; [exact (rat_ret _ _ _ (text_ua_uenv X T uacc)) | ].
  intros uenv Hu. cbv beta in Hu. subst uenv.
  eapply if_returns_bind.
  { refine (rat_if_returns _ _ _
              (fun r => r = SimplifyPort.Expr_builder.Apply_cont ac2)
              (text_eb_no_rewrite_apply_cont X T _ ac2) _).
    unfold SimplifyPort.Expr_builder.no_rewrite_apply_cont,
      SimplifyPort.Expr_builder.apply_continuation_shortcuts.
    repeat m_assoc.
    eapply if_returns_bind;
      [exact (rat_ret _ _ _ (ac_import_continuation R X U TM ac2)) | ].
    intros c Hc. cbv beta in Hc. rewrite Hac2 in Hc. cbn in Hc. subst c.
    repeat m_assoc.
    eapply if_returns_bind.
    { refine (rat_if_returns _ _ _ (fun o => o = None)
                (text_ue_find_continuation_shortcut X T _ cont) _).
      unfold SimplifyPort.env.Upwards_env.find_continuation_shortcut.
      eapply if_returns_bind;
        [exact (rat_ret _ _ _ (cmap_find_or_null R X U TM _ cont _)) | ].
      intros o Ho. cbv beta in Ho. unfold shortcut_of, ue_of in Hsc.
      rewrite Hsc in Ho. subst o. cbn. m_ret. reflexivity. }
    intros o Ho. cbv beta in Ho. subst o. cbv iota. m_pure. m_ret.
    reflexivity. }
  intros r Hr. cbv beta in Hr.
  destruct r; cbn in Hr; try discriminate. injection Hr as <-.
  cbv beta iota.
  set (ac_m2 := Apply_cont_expr (ac_continuation ac_m) args_m'
                  (ac_trap_action ac_m)).
  assert (Hreads2 : apply_cont_reads R X t ac_m2).
  { unfold apply_cont_reads. rewrite Hac2. cbn. rewrite Htrap.
    split; [exact Hk | split; [exact Hargs | exact I]]. }
  eapply (if_returns_bind _ _
            (fun tr =>
               match tr with
               | T3 re cm no =>
                 exists e' : expr,
                   rebuilt_reads X re e'
                   /\ rebuilt_under good tenv after (Apply_cont ac_m) e'
                   /\ names_read U no (free_variables_of_expr e')
               end)).
  { repeat m_assoc.
    eapply if_returns_bind;
      [exact (rat_ret _ _ _ (ac_get_continuation X A t)) | ].
    intros c Hc. cbv beta in Hc. rewrite Hac2 in Hc. cbn in Hc. subst c.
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
                 exit_cont w = ac_continuation ac_m ->
                 (after vars w o <-> o = Leaves w)).
      { intros vars w o Hw. rewrite <- Hk in Hw.
        exact (proj1 (Hanswers cont vars w o Hw) Hstays). }
      destruct cie; try contradiction; cbv iota;
        m_any is_cold'; m_with (ac_free_names R X U TM t ac_m2 Hreads2)
          as no Hno; m_any size; m_any cm;
        m_with (re_create_apply_cont R X U TM is_cold' t ac_m2 Hreads2)
          as re Hre;
        m_ret; exists (Apply_cont ac_m2);
        (split; [exact Hre | split; [ | exact Hno]]);
        exact (rebuilt_stays good tenv after ac_m args_m' Hcan Hsame).
    - pose proof Hunr as (_ & _ & Hcie). rewrite Ecie in Hcie.
      assert (Hfail : forall (vars : env) (w : exit_world) (o : ending),
                 exit_cont w = ac_continuation ac_m ->
                 (after vars w o <-> o = Fails)).
      { intros vars w o Hw. rewrite <- Hk in Hw.
        exact (proj2 (Hanswers cont vars w o Hw) Hunr). }
      destruct cie; try contradiction; cbv iota.
      m_with (re_create_invalid R X U TM
                (SimplifyPort.decl.Flambda.Invalid
                   .Apply_cont_of_unreachable_continuation cont)) as re Hre.
      m_ret. exists Invalid. split; [exact Hre | split].
      + exact (rebuilt_unreachable good tenv after ac_m Hfail).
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
                 /\ (forall x : variable,
                       In x (names_of U
                               (SimplifyPort.env.Upwards_acc
                                  .name_occurrences t'))
                       <-> In x (names ++ free_variables_of_expr e'))
                 /\ SimplifyPort.env.Upwards_acc.lifted_constants t'
                    = SimplifyPort.env.Upwards_acc.lifted_constants
                        (ua_text X uacc)
                 /\ SimplifyPort.env.Upwards_acc.flow_result t'
                    = SimplifyPort.env.Upwards_acc.flow_result
                        (ua_text X uacc))
              (text_ua_add_free_names X T uacc no) _).
    unfold SimplifyPort.env.Upwards_acc.add_free_names.
    m_with (names_union R X U TM
              (SimplifyPort.env.Upwards_acc.name_occurrences (ua_text X uacc))
              no) as no' Hno'.
    m_ret. cbn. split; [reflexivity |]. split; [reflexivity |].
    split; [| split; reflexivity].
    unfold uacc_names, names_read in Hnames. unfold names_read in Hno.
    cbv beta in Hno'.
    intros x. rewrite Hno', in_app_iff, (Hnames x), (Hno x). reflexivity. }
  intros uacc1 (Hu1 & Hc1 & Hn1 & Hl1 & Hf1).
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
                        (ua_text X uacc1)
                 /\ SimplifyPort.env.Upwards_acc.lifted_constants t'
                    = SimplifyPort.env.Upwards_acc.lifted_constants
                        (ua_text X uacc1)
                 /\ SimplifyPort.env.Upwards_acc.flow_result t'
                    = SimplifyPort.env.Upwards_acc.flow_result
                        (ua_text X uacc1))
              (text_ua_add_cost_metrics X T cm uacc1) _).
    unfold SimplifyPort.env.Upwards_acc.add_cost_metrics.
    m_any cm'. m_ret. cbn. auto. }
  intros uacc2 (Hu2 & Hc2 & Hn2 & Hl2 & Hf2).
  apply (Hafter re uacc2 e' Hre Hreb).
  - unfold ue_of. rewrite Hu2, Hu1. reflexivity.
  - rewrite Hc2, Hc1. reflexivity.
  - unfold uacc_names, names_read. rewrite Hn2. exact Hn1.
  - split; [rewrite Hl2, Hl1; reflexivity | rewrite Hf2, Hf1; reflexivity].
Qed.

From OxCamlFlambda2 Require Import FlambdaKindModel FlambdaMapSpec
  FlambdaNominalSpec FlambdaUnusedParamsSpec.
From OxCamlFlambda2 Require FlambdaApplySpec.
From SimplifyPortAgainstModel Require Import SimplifyContractsSpec
  SimplifyExprInlineReadingsSpec SimplifyExprInlineContractsSpec
  SimplifyApplyContDropInlineSpec SimplifyApplyContInlineProofs
  SimplifyApplyContDropProofs SimplifyExprRewriteReadingsSpec
  SimplifyExprRewriteContractsSpec FlambdaModelParamsDroppedSpec
  FlambdaPortIntArithOtherSideResultSpec SimplifyExprUpRelationRwSpec
  SimplifyExprUpRelationRwProofs.

(* (U) OF SimplifyApplyContDropProofs.v, ITS STATEMENT AND PROOF COPIED,
   with [ac_acc_same] given to [after_rebuild], as above. *)
Lemma rebuild_apply_cont_dropping_acc :
  forall (R : readings) (X : expr_readings) (U : up_readings)
    (W : rewrite_readings),
    cmaps X -> apply_conts X -> up_texts X -> up_terms R X U ->
    rewrites R X W ->
    forall (good : FlambdaTypingEnv.Typing_env.t ->
                   FlambdaValueSpec.static_env -> FlambdaSemanticsSpec.env ->
                   Prop)
      (tenv : FlambdaTypingEnv.Typing_env.t)
      (after : FlambdaModelExitsSpec.answers) (mask : list bool)
      (names : list FlambdaModel.variable) (ac_m : FlambdaModel.apply_cont)
      (ac : SimplifyPort.decl.Apply_cont_expr.t)
      (args : list SimplifyPort.decl.Simple.t)
      (id : SimplifyPort.decl.Apply_cont_rewrite_id.t)
      (uacc : SimplifyPort.decl.Upwards_acc.t)
      (after_rebuild : SimplifyPort.decl.Simplify_common.after_rebuild)
      (Q : SimplifyPort.decl.Rebuilt_expr.t * SimplifyPort.decl.Upwards_acc.t
           -> Prop),
      apply_cont_described R X tenv ac_m ac args ->
      FlambdaModel.ac_trap_action ac_m = None ->
      specialised_to X U uacc (fst (fst (ac_parts X ac))) id = None ->
      stays_dropping X W uacc (fst (fst (ac_parts X ac))) mask
      \/ unreachable_dropping X W uacc (fst (fst (ac_parts X ac))) mask ->
      uacc_answers_dropping X W uacc (fst (fst (ac_parts X ac))) mask after ->
      uacc_names X U uacc names ->
      (forall (re : SimplifyPort.decl.Rebuilt_expr.t)
         (uacc' : SimplifyPort.decl.Upwards_acc.t) (e' : FlambdaModel.expr),
         rebuilt_reads X re e' ->
         FlambdaModelExitsSpec.rebuilt_under good tenv
           (FlambdaModelExitsSpec.answers_dropping
              (FlambdaModel.ac_continuation ac_m) (Some mask) after)
           (FlambdaModel.Apply_cont ac_m) e' ->
         ue_of X uacc' = ue_of X uacc ->
         SimplifyPort.env.Upwards_acc.creation_dacc (ua_text X uacc')
         = SimplifyPort.env.Upwards_acc.creation_dacc (ua_text X uacc) ->
         uacc_names X U uacc'
           (names ++ FlambdaBindersSpec.free_variables_of_expr e') ->
         ac_acc_same X uacc uacc' ->
         if_returns (after_rebuild re uacc') Q) ->
      if_returns
        (SimplifyPort.Simplify_apply_cont_expr.rebuild_apply_cont args id ac
           uacc after_rebuild)
        Q.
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
                 /\ (forall x : variable,
                       In x (names_of U
                               (SimplifyPort.env.Upwards_acc
                                  .name_occurrences t'))
                       <-> In x (names ++ free_variables_of_expr e'))
                 /\ SimplifyPort.env.Upwards_acc.lifted_constants t'
                    = SimplifyPort.env.Upwards_acc.lifted_constants
                        (ua_text X uacc)
                 /\ SimplifyPort.env.Upwards_acc.flow_result t'
                    = SimplifyPort.env.Upwards_acc.flow_result
                        (ua_text X uacc))
              (text_ua_add_free_names X T uacc no) _).
    unfold SimplifyPort.env.Upwards_acc.add_free_names.
    m_with (names_union R X U TM
              (SimplifyPort.env.Upwards_acc.name_occurrences (ua_text X uacc))
              no) as no' Hno'.
    m_ret. cbn. split; [reflexivity | split; [reflexivity | ]].
    split; [| split; reflexivity].
    unfold uacc_names, names_read in Hnames. unfold names_read in Hno.
    cbv beta in Hno'.
    intros x. rewrite Hno', in_app_iff, (Hnames x), (Hno x). reflexivity. }
  intros uacc1 (Hu1 & Hc1 & Hn1 & Hl1 & Hf1).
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
                        (ua_text X uacc1)
                 /\ SimplifyPort.env.Upwards_acc.lifted_constants t'
                    = SimplifyPort.env.Upwards_acc.lifted_constants
                        (ua_text X uacc1)
                 /\ SimplifyPort.env.Upwards_acc.flow_result t'
                    = SimplifyPort.env.Upwards_acc.flow_result
                        (ua_text X uacc1))
              (text_ua_add_cost_metrics X T cm uacc1) _).
    unfold SimplifyPort.env.Upwards_acc.add_cost_metrics.
    m_any cm'. m_ret. cbn. auto. }
  intros uacc2 (Hu2 & Hc2 & Hn2 & Hl2 & Hf2).
  apply (Hafter re uacc2 e' Hre Hreb).
  - unfold ue_of. rewrite Hu2, Hu1. reflexivity.
  - rewrite Hc2, Hc1. reflexivity.
  - unfold uacc_names, names_read. rewrite Hn2. exact Hn1.
  - split; [rewrite Hl2, Hl1; reflexivity | rewrite Hf2, Hf1; reflexivity].
Qed.

(* (U) OF SimplifyApplyContDropInlineProofs.v, ITS STATEMENT AND PROOF
   COPIED, with [ac_acc_same] given to [after_rebuild], as above. *)
Lemma rebuild_ac_dropped_inlined_acc :
  forall (R : readings) (X : expr_readings) (U : up_readings)
    (I : inline_readings) (W : rewrite_readings),
    cmaps X -> apply_conts X -> up_texts X -> up_terms R X U ->
    inline_texts X -> inline_terms R X U I -> create_simple_is_simple ->
    simple_equal_is_equality R ->
    rewrites R X W ->
    forall (good good' : FlambdaTypingEnv.Typing_env.t ->
                         FlambdaValueSpec.static_env ->
                         FlambdaSemanticsSpec.env -> Prop)
      (tenv target_env : FlambdaTypingEnv.Typing_env.t)
      (after : FlambdaModelExitsSpec.answers) (mask : list bool)
      (params : list FlambdaModel.variable)
      (metadata : FlambdaModel.handler_metadata)
      (handler handler' : FlambdaModel.expr)
      (names : list FlambdaModel.variable) (ac_m : FlambdaModel.apply_cont)
      (ac : SimplifyPort.decl.Apply_cont_expr.t)
      (args : list SimplifyPort.decl.Simple.t)
      (id : SimplifyPort.decl.Apply_cont_rewrite_id.t)
      (uacc : SimplifyPort.decl.Upwards_acc.t)
      (after_rebuild : SimplifyPort.decl.Simplify_common.after_rebuild)
      (Q : SimplifyPort.decl.Rebuilt_expr.t * SimplifyPort.decl.Upwards_acc.t
           -> Prop),
      apply_cont_described R X tenv ac_m ac args ->
      FlambdaModel.ac_trap_action ac_m = None ->
      specialised_to X U uacc (fst (fst (ac_parts X ac))) id = None ->
      shortcut_of X uacc (fst (fst (ac_parts X ac))) = None ->
      rewrite_mask X W uacc (fst (fst (ac_parts X ac))) mask ->
      inlined_to X U I uacc (fst (fst (ac_parts X ac))) params
        (FlambdaModel.hm_params_kinds metadata) handler' ->
      uacc_rebuilds X I uacc ->
      FlambdaMapSpec.distinct params = true ->
      (forall args_m : list FlambdaModel.simple,
         Forall2 (simple_reads R) (FlambdaUnusedParamsSpec.keep mask args)
           args_m ->
         forall x : FlambdaModel.variable,
           In x (FlambdaUnusedParamsSpec.keep (own_mask params args_m) params)
           -> ~ FlambdaNominalSpec.var_free_in_simples x
                  (FlambdaUnusedParamsSpec.keep (own_mask params args_m)
                     args_m)) ->
      FlambdaModelExitsSpec.application_starts good good' params metadata
        tenv (FlambdaUnusedParamsSpec.keep mask (FlambdaModel.ac_args ac_m))
        target_env ->
      FlambdaModelExitsSpec.answers_stable params after ->
      FlambdaModelExitsSpec.rebuilt_under good' target_env after handler
        handler' ->
      uacc_names X U uacc names ->
      (forall (re : SimplifyPort.decl.Rebuilt_expr.t)
         (uacc' : SimplifyPort.decl.Upwards_acc.t) (e' : FlambdaModel.expr),
         rebuilt_reads X re e' ->
         FlambdaModelExitsSpec.rebuilt_under good tenv
           (FlambdaModelExitsSpec.answers_dropping
              (FlambdaModel.ac_continuation ac_m) (Some mask)
              (FlambdaModelExitsSpec.answers_through
                 (FlambdaModel.ac_continuation ac_m) params metadata handler
                 after))
           (FlambdaModel.Apply_cont ac_m) e' ->
         (exists args_m : list FlambdaModel.simple,
            Forall2 (simple_reads R) (FlambdaUnusedParamsSpec.keep mask args)
              args_m
            /\ e'
               = FlambdaApplySpec.let_params
                   (FlambdaUnusedParamsSpec.keep (own_mask params args_m)
                      params)
                   (FlambdaUnusedParamsSpec.keep (own_mask params args_m)
                      (FlambdaModel.hm_params_kinds metadata))
                   (FlambdaUnusedParamsSpec.keep (own_mask params args_m)
                      args_m)
                   handler') ->
         ue_of X uacc' = ue_of X uacc ->
         SimplifyPort.env.Upwards_acc.creation_dacc (ua_text X uacc')
         = SimplifyPort.env.Upwards_acc.creation_dacc (ua_text X uacc) ->
         uacc_names X U uacc'
           (names ++ FlambdaBindersSpec.free_variables_of_expr e') ->
         ac_acc_same X uacc uacc' ->
         if_returns (after_rebuild re uacc') Q) ->
      if_returns
        (SimplifyPort.Simplify_apply_cont_expr.rebuild_apply_cont args id ac
           uacc after_rebuild)
        Q.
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
                 /\ (forall x : variable,
                       In x (names_of U
                               (SimplifyPort.env.Upwards_acc
                                  .name_occurrences t'))
                       <-> In x (names ++ free_variables_of_expr e0))
                 /\ SimplifyPort.env.Upwards_acc.lifted_constants t'
                    = SimplifyPort.env.Upwards_acc.lifted_constants
                        (ua_text X uacc)
                 /\ SimplifyPort.env.Upwards_acc.flow_result t'
                    = SimplifyPort.env.Upwards_acc.flow_result
                        (ua_text X uacc))
              (text_ua_add_free_names X T uacc no) _).
    unfold SimplifyPort.env.Upwards_acc.add_free_names.
    m_with (names_union R X U TM
              (SimplifyPort.env.Upwards_acc.name_occurrences (ua_text X uacc))
              no) as no' Hno'.
    m_ret. cbn. split; [reflexivity | split; [reflexivity | ]].
    split; [| split; reflexivity].
    unfold uacc_names, names_read in Hnames. unfold names_read in Hno.
    cbv beta in Hno'.
    intros x. rewrite Hno', in_app_iff, (Hnames x), (Hno x). reflexivity. }
  intros uacc1 (Hu1 & Hc1 & Hn1 & Hl1 & Hf1).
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
                        (ua_text X uacc1)
                 /\ SimplifyPort.env.Upwards_acc.lifted_constants t'
                    = SimplifyPort.env.Upwards_acc.lifted_constants
                        (ua_text X uacc1)
                 /\ SimplifyPort.env.Upwards_acc.flow_result t'
                    = SimplifyPort.env.Upwards_acc.flow_result
                        (ua_text X uacc1))
              (text_ua_add_cost_metrics X T cm uacc1) _).
    unfold SimplifyPort.env.Upwards_acc.add_cost_metrics.
    m_any cm'. m_ret. cbn. auto. }
  intros uacc2 (Hu2 & Hc2 & Hn2 & Hl2 & Hf2).
  apply (Hafter re uacc2 e0 Hre Hreb').
  - exists (keep mask0 args_m'). split; [exact Hargs' | reflexivity].
  - unfold ue_of. rewrite Hu2, Hu1. reflexivity.
  - rewrite Hc2, Hc1. reflexivity.
  - unfold uacc_names, names_read. rewrite Hn2. exact Hn1.
  - split; [rewrite Hl2, Hl1; reflexivity | rewrite Hf2, Hf1; reflexivity].
Qed.


(* ======================================================================== *)
(* The way up: the case                                                     *)
(* ======================================================================== *)

Import SimplifyPort.Port_monad SimplifyPort.Kit_laws.
From SimplifyPortAgainstModel Require Import SimplifyInvalidCorrectProofs
  SimplifySwitchUpContractsSpec.
Import SimplifyStatesSpec SimplifyCodesSpec SimplifyCodesDecl
  SimplifyReachedSpec SimplifyReachedProofs SimplifyHeldLawsSpec
  SimplifyHeldLawsProofs SimplifyDeclCallsSpec SimplifyTextCallsSpec
  SimplifyListTactics SimplifyStatesProofs SimplifyExprCorrectProofs
  SimplifyInvalidCorrectProofs SimplifyApplyContCorrectProofs
  SimplifyApplyContUpCorrectSpec.

(* What the text of [notify_removed] keeps of the accumulator, by the
   field of [switches_up]: where it returns, the text of the accumulator
   that it answers is that of the accumulator given with, for some cost
   metrics, its cost metrics updated to them. *)
Lemma notify_removed_text_ac (R : readings) (X : expr_readings)
    (S : switch_readings) (U : up_readings) (SU : switch_up_readings) :
  switches_up R X S U SU ->
  forall (op : SimplifyPort.decl.Removed_operations.t)
    (uacc uacc1 : SimplifyPort.decl.Upwards_acc.t) (n : nat)
    (s s1 : ocaml_state),
    run (SimplifyPort.decl.Upwards_acc.notify_removed op uacc) n s
    = Returned uacc1 s1 ->
    exists cm,
      ua_text X uacc1
      = SimplifyPort.env.Upwards_acc.update_cost_metrics (ua_text X uacc) cm.
Proof.
  intros SWU op uacc uacc1 n s s1 Hr.
  pose proof (text_ua_notify_removed R X S U SU SWU op uacc n s) as Ht.
  rewrite run_bind, Hr in Ht. rewrite run_ret in Ht.
  unfold SimplifyPort.env.Upwards_acc.notify_removed in Ht.
  rewrite run_bind in Ht.
  destruct (run (SimplifyPort.decl.Cost_metrics.notify_removed op
                   (SimplifyPort.env.Upwards_acc.cost_metrics
                      (ua_text X uacc))) n s) as [cm s2 | |];
    try discriminate.
  rewrite run_ret in Ht. inversion Ht as [[H0 H1]]. exists cm. exact H0.
Qed.

(* The variables matched in the goal are taken apart. *)
Ltac take_apart_ac :=
  repeat match goal with
         | |- context [match ?x with _ => _ end] => is_var x; destruct x
         end.

Ltac factor_ac :=
  match goal with
  | |- run (bind ?m ?f) ?n ?s = run (bind (bind ?m ?f') ?g) ?n ?s =>
      rewrite (run_bind_assoc m f' g n s); apply run_bind_ext;
      let a := fresh "a" in
      intros a ? ?; take_apart_ac; cbn beta iota zeta; factor_ac
  | |- run _ ?n ?s = run (bind (ret ?p) ?g) ?n ?s =>
      rewrite run_bind, run_ret; reflexivity
  end.

(* The text of [rebuild_apply_cont] calls [after_rebuild] at its end: with
   any [after_rebuild] [k], at every fuel and state, it runs as the text
   with [rebuilt_pair] and then [k] on the pair that it answers. *)
Lemma rebuild_apply_cont_factor :
  forall (args : list SimplifyPort.decl.Simple.t)
    (id : SimplifyPort.decl.Apply_cont_rewrite_id.t)
    (ac : SimplifyPort.decl.Apply_cont_expr.t)
    (uacc : SimplifyPort.decl.Upwards_acc.t)
    (k : SimplifyPort.decl.Simplify_common.after_rebuild) (n : nat)
    (s : ocaml_state),
    run (SimplifyPort.Simplify_apply_cont_expr.rebuild_apply_cont args id ac
           uacc k) n s
    = run (bind
             (SimplifyPort.Simplify_apply_cont_expr.rebuild_apply_cont args
                id ac uacc rebuilt_pair)
             (fun p => k (fst p) (snd p))) n s.
Proof.
  intros args id ac uacc k n s.
  unfold SimplifyPort.Simplify_apply_cont_expr.rebuild_apply_cont,
    rebuilt_pair.
  factor_ac.
Qed.

(* The continuation of a described [Apply_cont] reads as the model's. *)
Lemma described_cont :
  forall (R : readings) (X : expr_readings)
    (tenv : FlambdaTypingEnv.Typing_env.t) (ac_m : FlambdaModel.apply_cont)
    (ac : SimplifyPort.decl.Apply_cont_expr.t)
    (args : list SimplifyPort.decl.Simple.t),
    apply_cont_described R X tenv ac_m ac args ->
    cont_of X (fst (fst (ac_parts X ac))) = FlambdaModel.ac_continuation ac_m.
Proof.
  intros R X tenv ac_m ac args [Hac _]. unfold apply_cont_reads in Hac.
  destruct (ac_parts X ac) as [[c a] t]. exact (proj1 Hac).
Qed.

(* At every choice of the clauses at a direct call: the proof that
   the theorem below had, with the names of the choice at [D]. *)
Theorem simplify_apply_cont_up_correct_gen : simplify_apply_cont_up_correct_gen_statement.
Proof.
  unfold simplify_apply_cont_up_correct_gen_statement, correct_up_case_gen,
    up_case,
    up_at.
  intros D starts R X S U W I SU Gs Iu Ps PRp PRt good C A T TM SWU HE HI IT CS
    SE RW LX LT HT HP Hkeeps f _ w se uacc ar n s out s' Hok Hpre Hrun.
  pose proof (inv_Lr starts) as Lr.
  unfold up_pre in Hpre.
  destruct Hpre as (Hh & [_ Hac] & Hdata & Hasks & Hacc & Hans & _ & Hnames).
  destruct Hh as [Hhse Hhu].
  change (held (record_states starts) s se) in Hhse.
  change (held (record_states starts) s uacc) in Hhu.
  unfold is_apply_cont in Hac. destruct Hac as [ac_m Hem].
  rewrite Hem in Hdata, Hasks.
  change (apply_cont_data R X (uw_tenv w) ac_m se) in Hdata.
  unfold the_asks_up_gen in Hasks.
  apply (gfp_unfold _ _
    (SimplifyExprGeneralChoiceProofs.asks_up_step_gen_monotone _ _ _ _ _ _ _ _ _
      _ _ _ _ _))
    in Hasks.
  unfold asks_up_step_gen, asks_up_clause_gen, asks_up_apply_cont in Hasks.
  cbv beta iota zeta in Hasks.
  destruct Hasks as (Htrap & Hcase).
  destruct Hdata as (ac & args & id & Hsimp & Hdesc).
  destruct (Hcase ac args id Hsimp) as (Hspec & Hst).
  destruct Hsimp as (sac & removed & cold & Hparts & Hsac).
  unfold the_answers_of in Hans.
  pose proof
    (SimplifyLetContAnswersExtraProofs.answers_related_extra_gives_extra
       _ _ _ _ _ _ _ _ _ _ _ _ Hans) as Hex.
  cbv beta in Hex.
  apply SimplifyLetContAnswersExtraProofs.answers_related_extra_gives in Hans.
  pose proof Hans as Hat.
  apply SimplifyLetContAnswersAtUseProofs.answers_related_at_use_gives
    in Hans.
  apply SimplifyLetContAnswersUnchangedProofs.answers_related_unchanged_gives
    in Hans.
  unfold SimplifyLetContUpClausesSpec.answers_related in Hans.
  destruct Hans as (handler_of & Hrel & _).
  destruct f as [| g].
  { cbn in Hrun. discriminate. }
  cbn [SimplifyPort.Simplify_expr.rebuild_expr] in Hrun.
  rewrite (match_t_parts _ HE) in Hrun. rewrite Hparts in Hrun.
  destruct g as [| g'].
  { cbn in Hrun. discriminate. }
  cbn beta iota zeta delta [SimplifyPort.Simplify_expr.rebuild_terminator]
    in Hrun.
  rewrite (sac_parts_eliminated _ HT) in Hrun. rewrite Hsac in Hrun.
  cbv beta iota in Hrun.
  rewrite <- run_bind_ret in Hrun.
  rewrite (text_up_apply_cont _ HT args id ac uacc _ n s) in Hrun.
  rewrite rebuild_apply_cont_factor, run_bind in Hrun.
  destruct (HP s se _ sac removed cold ac args id Hok Hhse Hparts Hsac)
    as [Hha Hhr].
  pose proof (Hkeeps args id ac uacc n s Hok (conj Hha Hhu)) as Kt.
  (* What the text with [rebuilt_pair] answers, in the three cases. *)
  assert (Hc :
            if_returns
              (SimplifyPort.Simplify_apply_cont_expr.rebuild_apply_cont args
                 id ac uacc rebuilt_pair)
              (fun p =>
                 exists e'' : FlambdaModel.expr,
                   rebuilt_reads X (fst p) e''
                   /\ FlambdaModelExitsSpec.rebuilt_under good (uw_tenv w)
                        (uw_after w) (FlambdaModel.Apply_cont ac_m) e''
                   /\ ue_of X (snd p) = ue_of X uacc
                   /\ SimplifyPort.env.Upwards_acc.creation_dacc
                        (ua_text X (snd p))
                      = SimplifyPort.env.Upwards_acc.creation_dacc
                          (ua_text X uacc)
                   /\ uacc_names X U (snd p)
                        (uw_names w
                         ++ FlambdaBindersSpec.free_variables_of_expr e'')
                   /\ ac_acc_same X uacc (snd p))).
  { destruct Hst as [Hst | [Hst | [(mask & Hdr) | [Hinl | Hext]]]].
    1-2:
      destruct (relates_answers R X U W I handler_of uacc (uw_after w) C Hrel)
        as (after1 & Hans1 & Hweak);
      apply (rebuild_apply_cont_up_acc R X U C A T TM good (uw_tenv w) after1
               (uw_names w) ac_m ac args id uacc rebuilt_pair _ Hdesc Htrap
               Hspec ltac:(tauto) Hans1 Hnames);
      intros re uacc' e' H1 H2 H3 H4 H5 H6 n0 s0;
      unfold rebuilt_pair, wp, ends; rewrite run_ret;
      exists e'; cbn [fst snd];
      (split; [exact H1 |]);
      (split; [exact (rebuilt_weaker good (uw_tenv w) after1 (uw_after w)
                        _ _ Hweak H2) |]);
      auto 7.
    { (* A rewrite that reads as a mask, the continuation staying or
         unreachable. *)
      destruct (relates_dropping R X U W I handler_of uacc (uw_after w) _ mask
                  Hrel Hdr) as (after0 & Hans0 & Hweak).
      pose proof (described_cont R X (uw_tenv w) ac_m ac args Hdesc)
        as Hcont.
      rewrite Hcont in Hweak.
      apply (rebuild_apply_cont_dropping_acc R X U W C A T TM RW good
               (uw_tenv w) after0 mask (uw_names w) ac_m ac args id uacc
               rebuilt_pair _ Hdesc Htrap Hspec Hdr Hans0 Hnames).
      intros re uacc' e' H1 H2 H3 H4 H5 H6 n0 s0.
      unfold rebuilt_pair, wp, ends. rewrite run_ret.
      exists e'. cbn [fst snd].
      split; [exact H1 |].
      split; [exact (rebuilt_weaker good (uw_tenv w) _ (uw_after w) _ _
                       Hweak H2) |].
      auto 7. }
    2: { (* A rewrite that adds extra arguments, the continuation staying
            or unreachable. *)
      destruct Hext
        as (Hsc & rw & mask & extra_mask & extra_m & Hrwk & Hrwr & Hlen
            & Hlene & Hcase5).
      pose proof (described_cont R X (uw_tenv w) ac_m ac args Hdesc)
        as Hcont.
      destruct (Hex _ rw mask extra_mask Hrwk Hrwr) as [Hsrel Hurel].
      destruct Hcase5
        as [(lets & tenv_in & Hstays & Huse & Hrb & Hpu & Hls & Hcanon
             & Hfree)
           | (Hunr & Huse)].
      - destruct (Hsrel Hstays) as (metadata & passes & after0 & Hweak & Hus).
        destruct (Hus id tenv_in (FlambdaModel.ac_args ac_m) extra_m lets Hpu)
          as (Hpass & Hstab).
        rewrite Hcont in Hweak, Hpass.
        assert (Hacm :
                  FlambdaModel.Apply_cont_expr
                    (FlambdaModel.ac_continuation ac_m)
                    (FlambdaModel.ac_args ac_m) None
                  = ac_m)
          by (destruct ac_m; cbn in *; subst; reflexivity).
        rewrite Hacm in Hpass.
        apply (rebuild_apply_cont_extra_lets_acc R X U W I (PRp s) (PRt s) C
                 A T TM IT HI RW LX (LT s) good (uw_tenv w) tenv_in after0
                 metadata mask extra_mask passes (uw_names w) ac_m ac args id
                 uacc rw extra_m lets rebuilt_pair _ Hdesc Htrap Hspec Hsc
                 Hrwk Hrwr Huse Hstays Hrb Hlen Hlene Hls Hcanon
                 (fun x kind d Hin => conj (Hfree x kind d Hin)
                                        (Hstab x kind d Hin))
                 Hpass Hnames).
        intros re uacc' e' H1 H2 H3 H4 H5 H6 n0 s0.
        unfold rebuilt_pair, wp, ends. rewrite run_ret.
        exists e'. cbn [fst snd].
        exact (conj H1 (conj (rebuilt_weaker good (uw_tenv w) _ (uw_after w)
                                _ _ Hweak H2)
                             (conj H3 (conj H4 (conj H5 H6))))).
      - pose proof (Hurel Hunr) as Hall. rewrite Hcont in Hall.
        apply (rebuild_apply_cont_extra_unreachable_acc R X U W C A T TM RW
                 LX good (uw_tenv w) (uw_after w) mask extra_mask (uw_names w)
                 ac_m ac args id uacc rw extra_m rebuilt_pair _ Hdesc Htrap
                 Hspec Hsc Hrwk Hrwr Huse Hunr Hlen Hlene Hall Hnames).
        intros re uacc' e' H1 H2 H3 H4 H5 H6 n0 s0.
        unfold rebuilt_pair, wp, ends. rewrite run_ret.
        exists e'. cbn [fst snd].
        exact (conj H1 (conj H2 (conj H3 (conj H4 (conj H5 H6))))). }
    destruct Hinl
      as (Hsc & Hiu & Hrb & mask & params & kinds & handler' & Hrw & Hin
          & Hlen & Hdist & Hcap).
    destruct Hat as (handler_of' & [Hrel' _] & Hent).
    destruct (Hent _ params kinds handler' Hin)
      as (target & tenv_use & args0 & _ & _ & _ & _ & Hmask & _ & Hkept).
    destruct (Hmask mask Hrw) as [Hp Hkd].
    destruct (Hkept mask Hrw)
      as (md_k & target_k & Hmdk & Hdistf & Hstab & Hrebk & Hstk).
    pose proof (Hstk id (uw_tenv w) (FlambdaModel.ac_args ac_m) Hiu)
      as Hstart.
    assert (Hkinds : FlambdaModel.hm_params_kinds md_k = kinds).
    { destruct Hmdk as [Hk _]. rewrite Hk.
      unfold FlambdaUnusedParamsSpec.keep_all_or. symmetry. exact Hkd. }
    assert (Hin' :
              inlined_to X U I uacc (fst (fst (ac_parts X ac))) params
                (FlambdaModel.hm_params_kinds md_k) handler')
      by (rewrite Hkinds; exact Hin).
    pose proof (described_cont R X (uw_tenv w) ac_m ac args Hdesc) as Hcont.
    apply (rebuild_ac_dropped_inlined_acc R X U I W C A T TM IT HI CS SE RW
             good good (uw_tenv w) target_k (uw_after w) mask params md_k
             (SimplifyExprUpRelationSpec.handler_body
                (handler_of' (fst (fst (ac_parts X ac)))))
             handler' (uw_names w) ac_m ac args id uacc rebuilt_pair _ Hdesc
             Htrap Hspec Hsc Hrw Hin' Hrb Hdist Hcap Hstart Hstab Hrebk
             Hnames).
    intros re uacc' e' H1 H2 _ H3 H4 H5 H6 n0 s0.
    unfold rebuilt_pair, wp, ends. rewrite run_ret.
    exists e'. cbn [fst snd].
    split; [exact H1 |]. split; [| auto 7].
    rewrite Hp in H2. rewrite Hp, Hkd in Hin.
    exact (relates_dropped_inlined R X U W I handler_of' uacc (uw_after w)
             _ mask handler' md_k good (uw_tenv w) ac_m e' Hrel' Hcont Hsc Hrw
             Hin Hmdk Hdistf Hlen H2). }
  specialize (Hc n s).
  unfold wp, ends in Hc, Kt.
  destruct (run (SimplifyPort.Simplify_apply_cont_expr.rebuild_apply_cont
                   args id ac uacc rebuilt_pair) n s)
    as [[re u] sA | eA sA |] eqn:Et; try discriminate.
  destruct Kt as (HokA & [HreA HuA] & GA & StA).
  change (held (record_states starts) sA re) in HreA.
  change (held (record_states starts) sA u) in HuA.
  destruct Hc as (e' & Hre' & Hrb & Hue & Hcr & Hnm & Hsame).
  cbn [fst snd] in *.
  cbv beta in Hrun. rewrite run_bind in Hrun.
  assert (HhA : held (record_states starts) sA (removed, u))
    by (split; [exact (held_later _ s sA _ Hhr GA) | exact HuA]).
  pose proof (inv_keeps_notify_removed starts removed u n sA HokA HhA) as Kn.
  unfold wp, ends in Kn.
  destruct (run (SimplifyPort.decl.Upwards_acc.notify_removed removed u)
              n sA) as [uacc1 sB | |] eqn:En; try discriminate.
  destruct Kn as (HokB & Hu1 & GB & StB).
  rewrite run_bind in Hrun.
  assert (Hc : exists (re' : SimplifyPort.decl.Rebuilt_expr.t)
                 (sC : ocaml_state),
             ok (record_states starts) sC
             /\ SimplifyStatesSpec.stays (record_states starts) sB sC
             /\ grows (record_states starts) sB sC
             /\ held (record_states starts) sC re'
             /\ (rebuilt_reads X re e' -> rebuilt_reads X re' e')
             /\ run (ar re' uacc1) n sC = Returned out s').
  { destruct cold.
    - pose proof (inv_keeps_mark_as_cold starts re n sB HokB
                    (held_later _ sA sB _ HreA GB)) as Km.
      pose proof (fun H =>
                    SimplifyExprInlineContractsSpec.re_mark_as_cold _ _ _ _
                      HI re e' H n sB) as Hmc.
      unfold wp, ends in Km, Hmc.
      destruct (run (SimplifyPort.decl.Rebuilt_expr.mark_as_cold re) n sB)
        as [re' sC | |] eqn:Em; try discriminate.
      destruct Km as (HokC & HreC & GC & StC).
      exists re', sC. split; [exact HokC |]. split; [exact StC |].
      split; [exact GC |]. split; [exact HreC |].
      split; [exact Hmc | exact Hrun].
    - rewrite run_ret in Hrun.
      exists re, sB. split; [exact HokB |].
      split; [exact (stays_refl _ Lr sB) |].
      split; [exact (grows_refl _ sB) |].
      split; [exact (held_later _ sA sB _ HreA GB) |].
      split; [exact (fun H => H) | exact Hrun]. }
  destruct Hc as (re' & sC & HokC & StC & GC & HreC & Hreads & HrunC).
  assert (St0C : SimplifyStatesSpec.stays (record_states starts) s sC)
    by exact (stays_trans _ Lr s sB sC
                (stays_trans _ Lr s sA sB StA StB) StC).
  destruct (notify_removed_text_ac R X S U SU SWU removed u uacc1 n sA sB En)
    as [cm Hcm].
  exists sC, re', uacc1.
  split; [exact HokC |]. split; [exact St0C |].
  split; [| exact HrunC].
  unfold up_post.
  split; [split; [exact HreC | exact (held_later _ sB sC _ Hu1 GC)] |].
  split.
  { rewrite <- Hue. unfold ue_of. rewrite Hcm. reflexivity. }
  split.
  { rewrite <- Hcr. rewrite Hcm. reflexivity. }
  split.
  { rewrite Hcm. exact (proj2 Hsame). }
  exists e'. rewrite Hem.
  split; [exact (Hreads Hre') |].
  split; [exact Hrb |].
  split.
  { unfold the_acc_ok in Hacc |- *. destruct Hsame as [Hl Hf].
    rewrite <- Hl, <- Hf in Hacc. rewrite Hcm. exact Hacc. }
  unfold uacc_names in *. rewrite Hcm. exact Hnm.
Qed.

(* At [D_none], the theorem above. *)
Theorem simplify_apply_cont_up_correct : simplify_apply_cont_up_correct_statement.
Proof. exact (simplify_apply_cont_up_correct_gen D_none). Qed.
