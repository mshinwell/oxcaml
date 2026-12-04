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


(* The proof of the statement of SimplifyApplyContTrapSpec.v. Nothing
   here needs review but that the theorem has the statement of its name.
   Nothing is assumed in this file: the readings, the groups of contracts
   and the premises of the statement are premises of the theorem. The
   rules of the monad that it uses are in SimplifyApplyContProofs.v, the
   rebuilding of an unreachable application in
   SimplifyApplyContUpProofs.v. *)

From Stdlib Require Import ZArith List Setoid.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaValueSpec
  FlambdaSemanticsSpec FlambdaSemanticsLawsProofs FlambdaExitWorldSpec
  FlambdaBindersSpec.
From OxCamlFlambda2Types Require Import FlambdaTypingEnv FlambdaTypingEnvSpec
  FlambdaTypingEnvRefinementSpec FlambdaTypingEnvRefinementProofs.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.Simplify_apply_cont_expr SimplifyPort.Expr_builder
  SimplifyPort.Simplify_common.
Require SimplifyPort.env.Downwards_acc SimplifyPort.env.Upwards_acc
  SimplifyPort.env.Upwards_env.
From SimplifyPortAgainstModel Require Import FlambdaPortIntArithInvalidSpec
  FlambdaPortIntArithInvalidProofs SimplifyTactics SimplifyExprReadingsSpec
  SimplifyExprContractsSpec SimplifyExprUpReadingsSpec
  SimplifyExprUpContractsSpec SimplifyExprTrapContractsSpec
  SimplifyApplyContTrapSpec FlambdaModelExitsSpec FlambdaModelExitsProofs
  SimplifyApplyContProofs SimplifyApplyContUpProofs.
Import ListNotations.

(* An application that stays, rebuilt with its canonical arguments and
   any trap action: the machine does not execute trap actions. *)
Lemma rebuilt_stays_trap (good : Typing_env.t -> static_env -> env -> Prop)
    (tenv : Typing_env.t) (after : answers) (ac : apply_cont)
    (args' : list simple) (action' : option trap_action) :
  Forall2 (canonical_in_terms tenv) (ac_args ac) args' ->
  (forall (vars : env) (w : exit_world) (o : ending),
     exit_cont w = ac_continuation ac -> (after vars w o <-> o = Leaves w)) ->
  rebuilt_under good tenv after (Apply_cont ac)
    (Apply_cont (Apply_cont_expr (ac_continuation ac) args' action')).
Proof.
  intros Hcan Hsame. apply apply_cont_rebuilt.
  intros vars statics hp rd valuation vs Hstart Hcl Hev.
  pose proof (starts_satisfies good tenv statics vars valuation Hstart)
    as Hsat.
  pose proof (canonical_in_terms_simples tenv statics vars _ _ Hsat Hcan)
    as Hev'. rewrite Hev in Hev'.
  split.
  - intros w' Ha. apply Hsame in Ha; [ | reflexivity].
    injection Ha as ->.
    pose proof (proj2 (apply_cont_alone
                         (Apply_cont_expr (ac_continuation ac) args' action')
                         vars statics hp rd
                         (Leaves (Exit_world (ac_continuation ac) vs statics hp
                                    rd)))) as Hal.
    cbn [ac_args ac_continuation] in Hal. rewrite Hev' in Hal.
    exact (Hal eq_refl).
  - intros o Ho. apply (proj1 (apply_cont_alone _ vars statics hp rd o)) in Ho.
    cbn [ac_args ac_continuation] in Ho. rewrite Hev' in Ho. subst o.
    apply Hsame; reflexivity.
Qed.

Theorem rebuild_apply_cont_trap : rebuild_apply_cont_trap_statement.
Proof.
  intros R X U C A T TM TR good tenv after names ac_m ac args id uacc
    after_rebuild Q Hdesc Hnr Hspec Hcase Hanswers Hnames Hafter.
  destruct Hdesc as [Hac (args_m' & Hargs & Hcan)].
  unfold apply_cont_reads in Hac.
  destruct (ac_parts X ac) as [[cont args0] trap] eqn:Hp.
  cbn [fst snd] in Hspec, Hcase, Hnr.
  destruct Hac as (Hk & Hargs0 & Htr).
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
  eapply (if_returns_bind _ _
            (fun ac2 =>
               ac_parts X ac2 = (cont, args, trap)
               \/ ac_parts X ac2 = (cont, args, None))).
  { refine (rat_if_returns _ _ _
              (fun ac2 =>
                 ac_parts X ac2 = (cont, args, trap)
                 \/ ac_parts X ac2 = (cont, args, None))
              (text_sc_clear_demoted X TR uacc ac1) _).
    unfold SimplifyPort.Simplify_common
      .clear_demoted_trap_action_and_patch_unused_exn_bucket,
      SimplifyPort.Simplify_common.clear_demoted_trap_action,
      SimplifyPort.Simplify_common.patch_unused_exn_bucket.
    eapply (if_returns_bind _ _
              (fun ac2 =>
                 ac_parts X ac2 = (cont, args, trap)
                 \/ ac_parts X ac2 = (cont, args, None))).
    { eapply if_returns_bind; [exact (ac_trap_action X TR ac1) | ].
      intros t0 Ht0. rewrite Hac1 in Ht0. cbn in Ht0. subst t0.
      destruct trap as [[h | h rk] | ]; cbv iota.
      - m_any u1. m_any b1. m_any b2. destruct b2.
        + m_ret. left. exact Hac1.
        + eapply if_returns_weaken; [exact (ac_clear_trap_action X TR ac1) | ].
          intros a Ha. right. rewrite Ha, Hac1. reflexivity.
      - m_any u1. m_any b1. m_any b2. destruct b2.
        + m_ret. left. exact Hac1.
        + eapply if_returns_weaken; [exact (ac_clear_trap_action X TR ac1) | ].
          intros a Ha. right. rewrite Ha, Hac1. reflexivity.
      - m_ret. left. exact Hac1. }
    intros ac2 Hac2.
    eapply if_returns_bind; [exact (ac_is_raise X TR ac2) | ].
    intros b Hb. destruct b.
    - exfalso. destruct (Hb eq_refl) as (h & rk & Hr & Hh).
      destruct Hac2 as [E | E]; rewrite E in Hr, Hh; cbn in Hr, Hh;
        [exact (Hnr h rk Hr Hh) | discriminate Hr].
    - m_ret. exact Hac2. }
  intros ac2 Hac2'.
  assert (Hac2x : exists (t2 : option SimplifyPort.decl.Trap_action.t)
                    (t2m : option trap_action),
             ac_parts X ac2 = (cont, args, t2) /\ trap_reads X t2 t2m).
  { destruct Hac2' as [E | E];
      [exists trap, (FlambdaModel.ac_trap_action ac_m) | exists None, None];
      split; auto.
    exact Logic.I. }
  destruct Hac2x as (t2 & t2m & Hac2 & Htr2). clear Hac2'.
  cbv iota.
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
  set (ac_m2 := Apply_cont_expr (ac_continuation ac_m) args_m' t2m).
  assert (Hreads2 : apply_cont_reads R X t ac_m2).
  { unfold apply_cont_reads. rewrite Hac2. cbn.
    split; [exact Hk | split; [exact Hargs | exact Htr2]]. }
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
        exact (rebuilt_stays_trap good tenv after ac_m args_m' t2m Hcan
                 Hsame).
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
