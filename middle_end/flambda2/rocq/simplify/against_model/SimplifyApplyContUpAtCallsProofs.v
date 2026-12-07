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


(* THE PROOF OF THE STATEMENT OF SimplifyApplyContUpAtCallsSpec.v: THE
   WAY UP OF AN [Apply_cont] OF THE INDUCTION OVER A TERM, WITH THE
   EQUALITY OF SIMPLES ASKED AT THE CALLS OF AN INLINED USE ALONE.

   [simplify_apply_cont_up_at_calls]: the theorem of
   [simplify_apply_cont_up_at_calls_statement]. Its proof adapts the
   proof that [simplify_apply_cont_up_correct] in
   SimplifyApplyContUpCorrectProofs.v had before that theorem became
   the instance at [D_none] of [simplify_apply_cont_up_correct_gen].
   That earlier proof is now generalized over the choice [D]. Here
   no [D] is introduced, and the names in the tree are used:
   [correct_up_case], [the_asks_up], [asks_up_step_monotone],
   [asks_up_step] and [asks_up_clause], in place of their general
   forms. THE CHANGES FROM THAT EARLIER PROOF ARE LISTED BELOW.
   1. The name of the theorem and of its statement.
   2. The premises introduced: [inlined_use_own_calls] and
      [listlabels_map2_text_claim] in the place of
      [simple_equal_is_equality R].
   3. What the text with [rebuilt_pair] answers is stated at the fuel
      and the state of the run, and not in the form of all states.
   4. Of its five cases, the case of a handler inlined at the use is
      proved by [rebuild_ac_dropped_inlined_at_calls]
      (SimplifyApplyContInlineAtCallsProofs.v), from the state of the
      run, which has [ok] and holds the arguments, the rewrite id,
      the [Apply_cont] and the accumulator; its last four facts are
      given by a term, and not by [auto]. It comes before the four
      others, which are the lines in the tree, in the form of all states.
   5. That fact is not taken at the fuel and the state after it is
      proved: it is stated there.
   The first [Require Import] command names
   SimplifyApplyContInlineAtCallsSpec.v,
   SimplifyApplyContInlineAtCallsProofs.v and
   SimplifyApplyContUpAtCallsSpec.v. The [Require] and [Import]
   commands between it and the final [Require Import] of
   SimplifyApplyContUpCorrectProofs.v are the pre-theorem commands
   that the latter file had before its proof was generalized, in
   their order and grouping. The later direct [Require] commands
   for SimplifyExprGeneralChoiceSpec.v and
   SimplifyExprGeneralChoiceProofs.v are not repeated as direct
   commands here. The proof takes a definition of
   SimplifyApplyContUpCorrectProofs.v ([ac_acc_same]) and five lemmas
   ([described_cont], [notify_removed_text_ac],
   [rebuild_apply_cont_factor], [rebuild_apply_cont_up_acc] and
   [rebuild_apply_cont_dropping_acc]), where that earlier proof took
   them.

   NOTHING IS ASSUMED BY THIS FILE: each premise is a premise of the
   statement. The theorem shows nothing of the compiler beyond its
   statement. The head of SimplifyApplyContUpAtCallsSpec.v says what
   the statement asks less and more than the statement in the tree, and
   what may not hold of the compiler, as far as it is known.

   WHERE THE TEXT IS FROM. The proof adapts that earlier proof of
   [simplify_apply_cont_up_correct], now generalized as
   [simplify_apply_cont_up_correct_gen], with the names in the tree
   and the changes listed above. The inlined-handler case is placed
   before the other cases. No function of the compiler is transcribed
   in this file. *)

From SimplifyAgainstModel Require Import
  SimplifyApplyContInlineAtCallsSpec SimplifyApplyContInlineAtCallsProofs
  SimplifyApplyContUpAtCallsSpec.
From SimplifyAgainstModel Require Import SimplifyExprCorrectProofs
  SimplifyApplyContCorrectProofs SimplifyApplyContUpCorrectSpec.
From SimplifyAgainstModel Require SimplifyLetContUpClausesSpec
  SimplifyLetContAnswersAtUseProofs SimplifyLetContAnswersUnchangedProofs
  SimplifyLetContAnswersExtraProofs.
From SimplifyAgainstModel Require Import SimplifyApplyContExtraAccProofs.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaValueSpec
  FlambdaSemanticsSpec FlambdaSemanticsLawsProofs FlambdaExitWorldSpec
  FlambdaBindersSpec.
From OxCamlFlambda2Types Require Import FlambdaTypingEnv FlambdaTypingEnvSpec
  FlambdaTypingEnvRefinementSpec FlambdaTypingEnvRefinementProofs.
From Simplify Require Import Port_monad Kit_laws.
Require Simplify.Simplify_apply_cont_expr Simplify.Expr_builder.
Require Simplify.env.Downwards_acc Simplify.env.Upwards_acc
  Simplify.env.Upwards_env.
From SimplifyAgainstModel Require Import FlambdaPortIntArithInvalidSpec
  FlambdaPortIntArithInvalidProofs SimplifyTactics SimplifyExprReadingsSpec
  SimplifyExprContractsSpec SimplifyExprUpReadingsSpec
  SimplifyExprUpContractsSpec SimplifyApplyContUpSpec FlambdaModelExitsSpec
  FlambdaModelExitsProofs SimplifyApplyContProofs SimplifyApplyContUpProofs
  SimplifyExprUpRelationSpec SimplifyExprUpRelationProofs.
Import ListNotations.
From OxCamlFlambda2 Require Import FlambdaKind FlambdaContainerTypesSpec
  FlambdaNominalSpec FlambdaUnusedParamsSpec.
From OxCamlFlambda2 Require FlambdaInlineSpec.
From SimplifyAgainstModel Require Import SimplifyContractsSpec
  SimplifyExprInlineReadingsSpec SimplifyExprInlineContractsSpec
  SimplifyApplyContDropInlineSpec SimplifyApplyContInlineProofs
  SimplifyApplyContDropProofs SimplifyExprRewriteReadingsSpec
  SimplifyExprRewriteContractsSpec FlambdaModelParamsDroppedSpec
  FlambdaPortIntArithOtherSideResultSpec SimplifyExprUpRelationRwSpec
  SimplifyExprUpRelationRwProofs.
Import Simplify.Port_monad Simplify.Kit_laws.
From SimplifyAgainstModel Require Import SimplifyInvalidCorrectProofs
  SimplifySwitchUpContractsSpec.
Import SimplifyStatesSpec SimplifyCodesSpec SimplifyCodesDecl
  SimplifyReachedSpec SimplifyReachedProofs SimplifyHeldLawsSpec
  SimplifyHeldLawsProofs SimplifyDeclCallsSpec SimplifyTextCallsSpec
  SimplifyListTactics SimplifyStatesProofs SimplifyExprCorrectProofs
  SimplifyInvalidCorrectProofs SimplifyApplyContCorrectProofs
  SimplifyApplyContUpCorrectSpec.
From SimplifyAgainstModel Require Import SimplifyApplyContUpCorrectProofs.

Theorem simplify_apply_cont_up_at_calls : simplify_apply_cont_up_at_calls_statement.
Proof.
  unfold simplify_apply_cont_up_at_calls_statement, correct_up_case, up_case,
    up_at.
  intros starts R X S U W I SU Gs Iu Ps PRp PRt good C A T TM SWU HE HI IT CS
    OC MT RW LX LT HT HP Hkeeps f _ w se uacc ar n s out s' Hok Hpre Hrun.
  pose proof (inv_Lr starts) as Lr.
  unfold up_pre in Hpre.
  destruct Hpre as (Hh & [_ Hac] & Hdata & Hasks & Hacc & Hans & _ & Hnames).
  destruct Hh as [Hhse Hhu].
  change (held (record_states starts) s se) in Hhse.
  change (held (record_states starts) s uacc) in Hhu.
  unfold is_apply_cont in Hac. destruct Hac as [ac_m Hem].
  rewrite Hem in Hdata, Hasks.
  change (apply_cont_data R X (uw_tenv w) ac_m se) in Hdata.
  unfold the_asks_up in Hasks.
  apply (gfp_unfold _ _ (asks_up_step_monotone _ _ _ _ _ _ _ _ _ _ _ _ _))
    in Hasks.
  unfold asks_up_step, asks_up_clause, asks_up_apply_cont in Hasks.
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
  cbn [Simplify.Simplify_expr.rebuild_expr] in Hrun.
  rewrite (match_t_parts _ HE) in Hrun. rewrite Hparts in Hrun.
  destruct g as [| g'].
  { cbn in Hrun. discriminate. }
  cbn beta iota zeta delta [Simplify.Simplify_expr.rebuild_terminator]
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
            wp
              (Simplify.Simplify_apply_cont_expr.rebuild_apply_cont args
                 id ac uacc rebuilt_pair)
              (fun p _ =>
                 exists e'' : FlambdaTermLanguage.expr,
                   rebuilt_reads X (fst p) e''
                   /\ FlambdaModelExitsSpec.rebuilt_under good (uw_tenv w)
                        (uw_after w) (FlambdaTermLanguage.Apply_cont ac_m) e''
                   /\ ue_of X (snd p) = ue_of X uacc
                   /\ Simplify.env.Upwards_acc.creation_dacc
                        (ua_text X (snd p))
                      = Simplify.env.Upwards_acc.creation_dacc
                          (ua_text X uacc)
                   /\ uacc_names X U (snd p)
                        (uw_names w
                         ++ FlambdaBindersSpec.free_variables_of_expr e'')
                   /\ ac_acc_same X uacc (snd p))
              any_exn n s).
  { destruct Hst as [Hst | [Hst | [(mask & Hdr) | [Hinl | Hext]]]].
    4: { destruct Hinl
        as (Hsc & Hiu & Hrb & mask & params & kinds & handler' & Hrw & Hin
            & Hlen & Hdist & Hcap).
      destruct Hat as (handler_of' & [Hrel' _] & Hent).
      destruct (Hent _ params kinds handler' Hin)
        as (target & tenv_use & args0 & _ & _ & _ & _ & Hmask & _ & Hkept).
      destruct (Hmask mask Hrw) as [Hp Hkd].
      destruct (Hkept mask Hrw)
        as (md_k & target_k & Hmdk & Hdistf & Hstab & Hrebk & Hstk).
      pose proof (Hstk id (uw_tenv w) (FlambdaApplyContExpr.ac_args ac_m) Hiu)
        as Hstart.
      assert (Hkinds : FlambdaTermLanguage.hm_params_kinds md_k = kinds).
      { destruct Hmdk as [Hk _]. rewrite Hk.
        unfold FlambdaUnusedParamsSpec.keep_all_or. symmetry. exact Hkd. }
      assert (Hin' :
                inlined_to X U I uacc (fst (fst (ac_parts X ac))) params
                  (FlambdaTermLanguage.hm_params_kinds md_k) handler')
        by (rewrite Hkinds; exact Hin).
      pose proof (described_cont R X (uw_tenv w) ac_m ac args Hdesc) as Hcont.
      apply (rebuild_ac_dropped_inlined_at_calls starts R X U I W C A T TM IT HI
               CS OC MT RW good good (uw_tenv w) target_k (uw_after w) mask
               params md_k
               (SimplifyExprUpRelationSpec.handler_body
                  (handler_of' (fst (fst (ac_parts X ac)))))
               handler' (uw_names w) ac_m ac args id uacc rebuilt_pair _ n s Hok
               (conj Hha Hhu) Hdesc Htrap Hspec Hsc Hrw Hin' Hrb Hdist Hcap
               Hstart Hstab Hrebk Hnames).
      intros re uacc' e' H1 H2 _ H3 H4 H5 H6 n0 s0.
      unfold rebuilt_pair, wp, ends. rewrite run_ret.
      exists e'. cbn [fst snd].
      split; [exact H1 |].
      split; [| exact (conj H3 (conj H4 (conj H5 H6)))].
      rewrite Hp in H2. rewrite Hp, Hkd in Hin.
      exact (relates_dropped_inlined R X U W I handler_of' uacc (uw_after w)
               _ mask handler' md_k good (uw_tenv w) ac_m e' Hrel' Hcont Hsc Hrw
               Hin Hmdk Hdistf Hlen H2). }
    all:
      match goal with
      | |- wp ?m (fun a _ => @?Q0 a) any_exn ?n0 ?s0 =>
          enough (Hir : if_returns m Q0) by exact (Hir n0 s0)
      end.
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
    { (* A rewrite whose reading is a mask, the continuation staying or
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
    { (* A rewrite that adds extra arguments, the continuation staying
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
        destruct (Hus id tenv_in (FlambdaApplyContExpr.ac_args ac_m) extra_m lets Hpu)
          as (Hpass & Hstab).
        rewrite Hcont in Hweak, Hpass.
        assert (Hacm :
                  FlambdaApplyContExpr.Apply_cont_expr
                    (FlambdaApplyContExpr.ac_continuation ac_m)
                    (FlambdaApplyContExpr.ac_args ac_m) None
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
        exact (conj H1 (conj H2 (conj H3 (conj H4 (conj H5 H6))))). } }
  unfold wp, ends in Hc, Kt.
  destruct (run (Simplify.Simplify_apply_cont_expr.rebuild_apply_cont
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
  destruct (run (Simplify.decl.Upwards_acc.notify_removed removed u)
              n sA) as [uacc1 sB | |] eqn:En; try discriminate.
  destruct Kn as (HokB & Hu1 & GB & StB).
  rewrite run_bind in Hrun.
  assert (Hc : exists (re' : Simplify.decl.Rebuilt_expr.t)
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
      destruct (run (Simplify.decl.Rebuilt_expr.mark_as_cold re) n sB)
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
