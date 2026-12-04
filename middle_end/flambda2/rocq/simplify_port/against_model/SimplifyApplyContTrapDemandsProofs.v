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


(* The proof of the statement of
   SimplifyApplyContTrapDemandsSpec.v: the proof of
   [rebuild_apply_cont_trap] (SimplifyApplyContTrapProofs.v) walked
   again, carrying of the rebuilt term the fact [trap_demands_kept].
   The three branches of the text: the trap action kept (the model's
   term has the trap action of [ac_m]), cleared (it has none), and the
   continuation unreachable ([Invalid]). Two lemmas of the model's
   terms give the fact of each. *)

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
From OxCamlFlambda2 Require FlambdaWellFormedSpec.
From OxCamlFlambda2 Require FlambdaDemoteDemandsSpec.
From SimplifyPortAgainstModel Require Import SimplifyApplyContTrapProofs
  SimplifyApplyContTrapDemandsSpec.
Import ListNotations.

(* An [Apply_cont] of the continuation of [ac_m], with any arguments, and
   the trap action of [ac_m] or none: under every stack, its demands are
   among those of [ac_m], or, where it has none and [ac_m] has a trap
   action of [h], they are those of [ac_m] with [h] taken out of their
   stacks, under the stack without [h]. *)
Lemma trap_demands_kept_apply_cont (ac_m : FlambdaModel.apply_cont)
    (args' : list simple) (t2m : option trap_action) :
  t2m = FlambdaModel.ac_trap_action ac_m \/ t2m = None ->
  trap_demands_kept ac_m
    (Apply_cont
       (Apply_cont_expr (FlambdaModel.ac_continuation ac_m) args' t2m)).
Proof.
  intros Ht ts ds H.
  destruct ac_m as [k a t]. cbn [FlambdaModel.ac_trap_action
                                 FlambdaModel.ac_continuation] in *.
  destruct Ht as [-> | ->].
  - left. exists ds. split; [| apply incl_refl].
    cbn [FlambdaWellFormedSpec.trap_demands]. exact H.
  - destruct t as [[h | h rk] | ].
    + right. exists h. split; [reflexivity |].
      cbn in H. injection H as <-.
      exists [(k, FlambdaDemoteDemandsSpec.trap_stack_without h ts)].
      split; [reflexivity |].
      intros d' [<- | []]. exists (k, h :: ts).
      split; [right; left; reflexivity |].
      cbn [fst snd]. split; [reflexivity |].
      unfold FlambdaDemoteDemandsSpec.trap_stack_without. cbn.
      rewrite Pos.eqb_refl. reflexivity.
    + cbn in H. destruct ts as [| top rest]; [discriminate H |].
      destruct (Pos.eqb_spec top h) as [-> | _]; [| discriminate H].
      injection H as <-.
      right. exists h. split; [reflexivity |].
      exists [(k, FlambdaDemoteDemandsSpec.trap_stack_without h
                    (h :: rest))].
      split; [reflexivity |].
      intros d' [<- | []]. exists (k, rest).
      split; [left; reflexivity |].
      cbn [fst snd]. split; [reflexivity |].
      unfold FlambdaDemoteDemandsSpec.trap_stack_without. cbn.
      rewrite Pos.eqb_refl. reflexivity.
    + left. exists ds. split; [| apply incl_refl].
      cbn [FlambdaWellFormedSpec.trap_demands]. exact H.
Qed.

(* [Invalid] demands nothing. *)
Lemma trap_demands_kept_invalid (ac_m : FlambdaModel.apply_cont) :
  trap_demands_kept ac_m Invalid.
Proof.
  intros ts ds _. left. exists []. split; [reflexivity |].
  intros x [].
Qed.

Theorem rebuild_apply_cont_trap_demands : rebuild_apply_cont_trap_demands_statement.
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
             ac_parts X ac2 = (cont, args, t2) /\ trap_reads X t2 t2m
             /\ (t2m = FlambdaModel.ac_trap_action ac_m \/ t2m = None)).
  { destruct Hac2' as [E | E];
      [exists trap, (FlambdaModel.ac_trap_action ac_m) | exists None, None];
      (split; [exact E | split; [ | auto]]).
    - exact Htr.
    - exact Logic.I. }
  destruct Hac2x as (t2 & t2m & Hac2 & Htr2 & Ht2m). clear Hac2'.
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
                   /\ trap_demands_kept ac_m e'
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
        (split; [exact Hre | split; [ | split; [ | exact Hno]]]);
        first
          [ exact (rebuilt_stays_trap good tenv after ac_m args_m' t2m Hcan
                     Hsame)
          | exact (trap_demands_kept_apply_cont ac_m args_m' t2m Ht2m) ].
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
      m_ret. exists Invalid. split; [exact Hre | split; [ | split]].
      + exact (rebuilt_unreachable good tenv after ac_m Hfail).
      + exact (trap_demands_kept_invalid ac_m).
      + intros x. rewrite (names_empty R X U TM). reflexivity. }
  intros [re cm no] (e' & Hre & Hreb & Htk & Hno). cbv beta iota.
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
  apply (Hafter re uacc2 e' Hre Hreb Htk).
  - unfold ue_of. rewrite Hu2, Hu1. reflexivity.
  - rewrite Hc2, Hc1. reflexivity.
  - unfold uacc_names, names_read. rewrite Hn2. exact Hn1.
Qed.
