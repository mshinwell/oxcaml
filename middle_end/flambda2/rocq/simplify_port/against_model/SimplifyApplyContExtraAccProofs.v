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


(* The proofs of the statements of SimplifyApplyContExtraAccSpec.v: the
   proofs of [rebuild_apply_cont_extra_lets]
   (SimplifyApplyContExtraLetProofs.v) and of
   [rebuild_apply_cont_extra_unreachable] (SimplifyApplyContExtraProofs.v),
   adapted to carry the two fields through the steps at
   [UA.add_free_names] and [UA.add_cost_metrics]; the lemmas of those
   files are used by name. This file follows no file of the compiler; it
   names functions of Simplify's Rocq text and writes out none. *)

From Stdlib Require Import ZArith List Bool Lia.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaValueSpec FlambdaSemanticsSpec FlambdaExitWorldSpec
  FlambdaBindersSpec FlambdaNominalSpec FlambdaUnusedParamsSpec.
From OxCamlFlambda2Types Require Import FlambdaTypingEnv
  FlambdaTypingEnvRefinementSpec FlambdaTypingEnvRefinementProofs.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.Simplify_apply_cont_expr SimplifyPort.Expr_builder
  SimplifyPort.Apply_cont_rewrite.
Require SimplifyPort.env.Upwards_acc SimplifyPort.env.Upwards_env.
From SimplifyPortAgainstModel Require Import FlambdaPortIntArithInvalidSpec
  FlambdaPortIntArithInvalidProofs SimplifyTactics
  SimplifyExprReadingsSpec SimplifyExprContractsSpec
  SimplifyExprUpReadingsSpec SimplifyExprUpContractsSpec
  SimplifyExprRewriteReadingsSpec SimplifyExprRewriteContractsSpec
  SimplifyExprInlineReadingsSpec SimplifyExprInlineContractsSpec
  SimplifyApplyContDropProofs FlambdaModelExitsSpec FlambdaModelExitsProofs
  SimplifyApplyContProofs FlambdaModelLetContExtraSpec
  FlambdaModelLetContExtraProofs FlambdaModelLetContExtraMaskedSpec
  FlambdaModelLetContExtraMaskedProofs SimplifyApplyContExtraSpec
  SimplifyApplyContExtraProofs SimplifyApplyContExtraLetSpec.
From SimplifyPortAgainstModel Require Import SimplifyApplyContExtraProofs
  SimplifyApplyContExtraLetProofs.
From SimplifyPortAgainstModel Require Import SimplifyApplyContExtraAccSpec.
Import ListNotations.

Local Abbreviation EAt :=
  SimplifyPort.decl.Continuation_extra_params_and_args.Extra_arg.t.
Local Abbreviation Lt :=
  (FlambdaModel.variable * FlambdaKindModel.flambda_kind
   * FlambdaModel.named)%type.

Theorem rebuild_apply_cont_extra_lets_acc : rebuild_apply_cont_extra_lets_acc_statement.
Proof.
  intros R X U W I PRp PRt C A T TM IT IM RW LX LT good tenv tenv_in after
    metadata mask extra_mask passes names ac_m ac args id uacc rw extra_m lets
    after_rebuild Q Hdesc Htrap Hspec Hsc Hrwk Hrwr
    (eas & lts & Hfind & Hl1 & Hl2 & Hn & ->) Hstays Hreb Hlen Hlene Hchain
    Hcanon Hfresh Hpasses Hnames Hafter.
  assert (Hitems : items_read R I PRp eas extra_m lts extra_mask)
    by (apply items_of_nth; auto; congruence).
  destruct Hdesc as [Hac (args_m' & Hargs & Hcan)].
  unfold apply_cont_reads in Hac.
  destruct (ac_parts X ac) as [[cont args0] trap] eqn:Hp.
  cbn [fst snd] in Hspec, Hsc, Hrwk, Hstays.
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
  eapply if_returns_bind;
    [exact (rat_if_returns _ _ _ _ (text_ue_find_apply_cont_rewrite X T _ cont)
              (rat_ret _ _ _ (cmap_find_opt X C _ cont _))) | ].
  intros r Hr. cbv beta in Hr. unfold rewrite_of, ue_of in Hrwk.
  rewrite Hrwk in Hr. subst r.
  repeat m_assoc.
  eapply if_returns_bind;
    [exact (clear_demoted_no_trap R X U TM uacc ac1
              (f_equal snd Hac1)) | ].
  intros ac2 Hac2. rewrite Hac1 in Hac2. cbv iota.
  eapply if_returns_bind;
    [exact (eb_rewrite_lets R X U W I PRp PRt C T TM IT IM RW LX LT uacc rw
              mask extra_mask id ac2 cont args eas extra_m lts Hrwr Hfind
              Hitems Hac2 Hsc Hreb) | ].
  intros r (t & ss & Hac3 & Hss & Hcase). cbv beta iota.
  set (lets := lets_of lts) in *.
  set (ac_m2 := Apply_cont_expr (ac_continuation ac_m)
                  (keep mask args_m' ++ keep extra_mask extra_m)
                  (ac_trap_action ac_m)).
  assert (Hreads2 : apply_cont_reads R X t ac_m2).
  { unfold apply_cont_reads. rewrite Hac3. cbn. rewrite Htrap.
    split; [exact Hk | split; [ | exact Logic.I]].
    apply Forall2_app; [exact (Forall2_keep _ mask _ _ Hargs) | exact Hss]. }
  assert (Has : Forall2 (simple_as good tenv_in) (ac_args ac_m) args_m').
  { clear - Hcan Hcanon. induction Hcan; constructor; auto. }
  set (masked :=
         answers_masked_at (ac_continuation ac_m) metadata (Some mask)
           (places_of mask extra_mask) (Some extra_mask) passes after).
  assert (Hmasked_in :
            rebuilt_under good tenv_in masked (Apply_cont ac_m)
              (Apply_cont ac_m2)).
  { assert (Hl1' : length args_m' = length mask)
      by (rewrite <- (Forall2_length Has); exact Hlen).
    pose proof (apply_cont_masked_at_as good tenv_in after metadata (Some mask)
                  (places_of mask extra_mask) (Some extra_mask) passes ac_m
                  args_m' (keep extra_mask extra_m) Has Hpasses) as H.
    assert (Hat :
              at_places (places_of mask extra_mask) (keep mask args_m')
                (keep extra_mask extra_m)
              = keep mask args_m' ++ keep extra_mask extra_m).
    { unfold places_of.
      rewrite <- (length_keep mask args_m' Hl1'),
        <- (length_keep extra_mask extra_m Hlene).
      apply at_places_app. }
    cbn [keep_all_or] in H. rewrite Hat in H. exact H. }
  assert (Hmasked :
            rebuilt_under good tenv masked (Apply_cont ac_m)
              (nest_lets (rev lets) (Apply_cont ac_m2))).
  { apply (nest_lets_rebuilt good masked (Apply_cont ac_m) (Apply_cont ac_m2)
             (rev lets) tenv tenv_in Hchain); [ | exact Hmasked_in].
    intros x kind d Hin. apply in_rev in Hin.
    destruct (Hfresh x kind d Hin) as (Hx & Hps & Has').
    split; [exact Hx | ].
    exact (masked_at_stable [x] (ac_continuation ac_m) metadata (Some mask)
             (places_of mask extra_mask) (Some extra_mask) passes after Hps
             Has'). }
  eapply (if_returns_bind _ _
            (fun tr =>
               match tr with
               | T3 re cm no =>
                 exists e' : expr,
                   rebuilt_reads X re e'
                   /\ rebuilt_under good tenv masked (Apply_cont ac_m) e'
                   /\ names_read U no (free_variables_of_expr e')
               end)).
  { (* The application rebuilt, where [k] stays: its term and free
       names read. *)
    destruct Hcase as [[Hnil ->] | (build & -> & Hbuild)]; cbv iota.
    - (* No [Let]. *)
      rewrite Hnil in Hmasked. cbn in Hmasked.
      repeat m_assoc.
      eapply if_returns_bind;
        [exact (rat_ret _ _ _ (ac_get_continuation X A t)) | ].
      intros c Hc. cbv beta in Hc. rewrite Hac3 in Hc. cbn in Hc. subst c.
      unfold stays_kept in Hstays.
      destruct (cont_in_env X uacc cont) as [cie | ] eqn:Ecie;
        [ | contradiction].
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
      destruct cie; try contradiction; cbv iota;
        m_any is_cold'; m_with (ac_free_names R X U TM t ac_m2 Hreads2)
          as no Hno; m_any size; m_any cm;
        m_with (re_create_apply_cont R X U TM is_cold' t ac_m2 Hreads2)
          as re Hre;
        m_ret; exists (Apply_cont ac_m2);
        (split; [exact Hre | split; [exact Hmasked | exact Hno]]).
    - (* The [Let]s around the application. *)
      eapply if_returns_weaken.
      { apply (Hbuild _ (Apply_cont ac_m2)). cbv beta.
        repeat m_assoc.
        eapply if_returns_bind;
          [exact (rat_ret _ _ _ (ac_get_continuation X A t)) | ].
        intros c Hc. cbv beta in Hc. rewrite Hac3 in Hc. cbn in Hc. subst c.
        unfold stays_kept in Hstays.
        destruct (cont_in_env X uacc cont) as [cie | ] eqn:Ecie;
          [ | contradiction].
        eapply if_returns_bind.
        { refine (rat_if_returns _ _ _ (fun c => c = cie)
                    (text_ue_find_continuation X T _ cont) _).
          unfold SimplifyPort.env.Upwards_env.find_continuation.
          refine (if_returns_match_exn _ _ _ _ (fun c => c = cie) _ _ _ _).
          - exact (rat_ret _ _ _
                     (cmap_find_found R X U TM _ cont _ cie Ecie)).
          - intros u. apply if_returns_never. intros n s a s'.
            apply fatal_errorf_args_never_returns.
          - intros a Ha. m_ret. exact Ha. }
        intros c Hc. cbv beta in Hc. subst c.
        destruct cie; try contradiction; cbv iota;
          m_any is_cold'; m_with (ac_free_names R X U TM t ac_m2 Hreads2)
            as no Hno; m_any size; m_any cm;
          m_with (re_create_apply_cont R X U TM is_cold' t ac_m2 Hreads2)
            as re Hre;
          m_ret; (split; [exact Hre | exact Hno]). }
      intros [re cm no] (Hre & Hno).
      exists (nest_lets (rev lets) (Apply_cont ac_m2)).
      split; [exact Hre | split; [exact Hmasked | exact Hno]]. }
  intros [re cm no] (e' & Hre & Hreb' & Hno). cbv beta iota.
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
  intros uacc1 (Hu1 & Hc1 & Hn1 & Hlc1 & Hfl1).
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
  intros uacc2 (Hu2 & Hc2 & Hn2 & Hlc2 & Hfl2).
  apply (Hafter re uacc2 e' Hre Hreb').
  - unfold ue_of. rewrite Hu2, Hu1. reflexivity.
  - rewrite Hc2, Hc1. reflexivity.
  - unfold uacc_names, names_read. rewrite Hn2. exact Hn1.
  - split; [rewrite Hlc2, Hlc1; reflexivity | rewrite Hfl2, Hfl1; reflexivity].
Qed.

Theorem rebuild_apply_cont_extra_unreachable_acc : rebuild_apply_cont_extra_unreachable_acc_statement.
Proof.
  intros R X U W C A T TM RW LX good tenv after mask extra_mask names ac_m ac
    args id uacc rw extra_m after_rebuild Q Hdesc Htrap Hspec Hsc Hrwk Hrwr
    (eas & Hfind & Heas) Hstays Hlen Hlene Hevery Hnames Hafter.
  destruct (extras_in_scope R eas extra_m Heas) as (ss & -> & Hss).
  assert (Hlenss : length ss = length extra_mask)
    by (rewrite (Forall2_length Hss); exact Hlene).
  destruct Hdesc as [Hac (args_m' & Hargs & Hcan)].
  unfold apply_cont_reads in Hac.
  destruct (ac_parts X ac) as [[cont args0] trap] eqn:Hp.
  cbn [fst snd] in Hspec, Hsc, Hrwk, Hstays.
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
  eapply if_returns_bind;
    [exact (rat_if_returns _ _ _ _ (text_ue_find_apply_cont_rewrite X T _ cont)
              (rat_ret _ _ _ (cmap_find_opt X C _ cont _))) | ].
  intros r Hr. cbv beta in Hr. unfold rewrite_of, ue_of in Hrwk.
  rewrite Hrwk in Hr. subst r.
  repeat m_assoc.
  eapply if_returns_bind;
    [exact (clear_demoted_no_trap R X U TM uacc ac1
              (f_equal snd Hac1)) | ].
  intros ac2 Hac2. rewrite Hac1 in Hac2. cbv iota.
  eapply if_returns_bind;
    [exact (eb_rewrite_extra R X U W C T TM RW LX uacc rw mask extra_mask id
              ac2 cont args ss Hrwr Hfind Hlenss Hac2 Hsc) | ].
  intros r (t & -> & Hac3). cbv beta iota.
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
    intros c Hc. cbv beta in Hc. rewrite Hac3 in Hc. cbn in Hc. subst c.
    unfold unreachable_kept in Hstays.
    destruct (cont_in_env X uacc cont) as [cie | ] eqn:Ecie;
      [ | contradiction].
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
    destruct cie; try contradiction; cbv iota.
    m_with (re_create_invalid R X U TM
              (SimplifyPort.decl.Flambda.Invalid
                 .Apply_cont_of_unreachable_continuation cont)) as re Hre.
    m_ret. exists Invalid. split; [exact Hre | split].
    + exact (invalid_rebuilt_every good tenv after ac_m Hevery).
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
  intros uacc1 (Hu1 & Hc1 & Hn1 & Hlc1 & Hfl1).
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
  intros uacc2 (Hu2 & Hc2 & Hn2 & Hlc2 & Hfl2).
  apply (Hafter re uacc2 e' Hre Hreb).
  - unfold ue_of. rewrite Hu2, Hu1. reflexivity.
  - rewrite Hc2, Hc1. reflexivity.
  - unfold uacc_names, names_read. rewrite Hn2. exact Hn1.
  - split; [rewrite Hlc2, Hlc1; reflexivity | rewrite Hfl2, Hfl1; reflexivity].
Qed.
