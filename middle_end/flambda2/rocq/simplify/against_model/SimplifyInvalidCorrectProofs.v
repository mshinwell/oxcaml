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


(* The proofs of the statements of SimplifyInvalidCorrectSpec.v. This
   file follows no file of the compiler. *)

From Stdlib Require Import List.
From OxCamlFlambda2 Require FlambdaModel FlambdaSemanticsSpec
  FlambdaExitWorldSpec FlambdaAlphaSpec.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.Simplify_expr.
From SimplifyPort.decl Require Flambda Simplified_expr.
From SimplifyPortAgainstModel Require Import SimplifyCodesSpec
  SimplifyCodesDecl SimplifyReachedSpec SimplifyReachedProofs
  SimplifyHeldLawsSpec SimplifyHeldLawsProofs SimplifyDeclCallsSpec
  SimplifyTextCallsSpec SimplifyListTactics SimplifyStatesProofs
  SimplifyExprCorrectProofs SimplifyInvalidCorrectSpec
  FlambdaModelExitsProofs.
From SimplifyPortAgainstModel Require SimplifyExprInlineContractsSpec.
From SimplifyPortAgainstModel Require Import SimplifyExprGeneralChoiceSpec.
From SimplifyPortAgainstModel Require SimplifyExprGeneralChoiceProofs.

(* The model's [Invalid] leaves no world. *)
Lemma invalid_exits_no_world :
  forall vars statics hp rd (w : FlambdaExitWorldSpec.exit_world),
    FlambdaExitWorldSpec.exits_world
      (FlambdaModelExitsSpec.alone FlambdaModel.Invalid vars statics hp rd)
      w ->
    False.
Proof.
  intros vars statics hp rd w (n & last & Hr & Hs & _).
  unfold FlambdaModelExitsSpec.alone in Hr.
  destruct n as [| n]; cbn in Hr.
  - inversion Hr; subst. cbn in Hs. discriminate.
  - discriminate.
Qed.

(* So no use shows its exits, and none is needed. *)
Lemma invalid_exits_shown_all :
  forall good tenv k metadata,
    FlambdaModelExitsSpec.exits_shown_all good tenv FlambdaModel.Invalid k
      metadata [].
Proof.
  intros good tenv k metadata outers _.
  unfold FlambdaModelExitsSpec.exits_shown.
  intros vars statics hp rd w valuation _ _ _ Hex.
  exfalso. exact (invalid_exits_no_world vars statics hp rd w Hex).
Qed.

Section Down.
  Variable starts : run_start -> Prop.
  #[local] Abbreviation St := (record_states starts).

  Lemma inv_Lr : stays_laws St.
  Proof.
    exact
      (reached_stays_laws list_of_record (simplify_start starts)
         (simplify_seed starts)).
  Qed.

  Lemma inv_keeps_descr (expr : SimplifyPort.decl.Flambda.Expr.t) :
    call_keeps St expr (SimplifyPort.decl.Flambda.Expr.descr expr).
  Proof.
    keeps_by (mk_call _ _ (fun p => SimplifyPort.decl.Flambda.Expr.descr p))
      expr using (in_list calls_Flambda).
  Qed.

  Lemma inv_keeps_simplified_invalid
      (inv : SimplifyPort.decl.Flambda.Invalid.t) :
    call_keeps St inv
      (SimplifyPort.decl.Simplified_expr.simplified_invalid inv).
  Proof.
    keeps_by
      (mk_call _ _
         (fun p => SimplifyPort.decl.Simplified_expr.simplified_invalid p))
      inv using (in_list calls_Simplified_expr).
  Qed.

  Lemma inv_held_message (m : string) (s : ocaml_state) :
    ok St s -> held St s (SimplifyPort.decl.Flambda.Invalid.Message m).
  Proof.
    intro Hok.
    exact
      (held_of_ret_call list_of_record (simplify_start starts)
         (simplify_seed starts) (dcode_of string)
         (dcode_of SimplifyPort.decl.Flambda.Invalid.t)
         (fun p => SimplifyPort.decl.Flambda.Invalid.Message p) m s
         ltac:(in_values values_Flambda) Hok I).
  Qed.

  Lemma inv_keeps_create_invalid
      (inv : SimplifyPort.decl.Flambda.Invalid.t) :
    call_keeps St inv (SimplifyPort.decl.Rebuilt_expr.create_invalid inv).
  Proof.
    keeps_by
      (mk_call _ _ (fun p => SimplifyPort.decl.Rebuilt_expr.create_invalid p))
      inv using (in_list calls_Rebuilt_expr).
  Qed.

  Lemma inv_keeps_mark_as_cold (re : SimplifyPort.decl.Rebuilt_expr.t) :
    call_keeps St re (SimplifyPort.decl.Rebuilt_expr.mark_as_cold re).
  Proof.
    keeps_by
      (mk_call _ _ (fun p => SimplifyPort.decl.Rebuilt_expr.mark_as_cold p))
      re using (in_list calls_Rebuilt_expr).
  Qed.

  Lemma inv_keeps_notify_removed
      (op : SimplifyPort.decl.Removed_operations.t)
      (uacc : SimplifyPort.decl.Upwards_acc.t) :
    call_keeps St (op, uacc)
      (SimplifyPort.decl.Upwards_acc.notify_removed op uacc).
  Proof.
    keeps_by
      (mk_call _ _
         (fun p => SimplifyPort.decl.Upwards_acc.notify_removed (F p) (S p)))
      (op, uacc) using (in_list calls_Upwards_acc).
  Qed.
End Down.

(* What the text of [notify_removed] keeps of the accumulator: at every
   reading [X] with [invalid_up_texts] (its field
   [text_ua_notify_removed]), where [notify_removed] returns, the text of
   the accumulator that it answers is that of the accumulator given
   with, for some cost metrics, its cost metrics updated to them. *)
Lemma notify_removed_text :
  forall (X : expr_readings) (op : SimplifyPort.decl.Removed_operations.t)
    (uacc uacc1 : SimplifyPort.decl.Upwards_acc.t) (n : nat)
    (s s1 : ocaml_state),
    invalid_up_texts X ->
    run (SimplifyPort.decl.Upwards_acc.notify_removed op uacc) n s
    = Returned uacc1 s1 ->
    exists cm,
      ua_text X uacc1
      = SimplifyPort.env.Upwards_acc.update_cost_metrics (ua_text X uacc) cm.
Proof.
  intros X op uacc uacc1 n s s1 HT Hr.
  pose proof (text_ua_notify_removed _ HT op uacc n s) as Ht.
  rewrite run_bind, Hr in Ht. rewrite run_ret in Ht.
  unfold SimplifyPort.env.Upwards_acc.notify_removed in Ht.
  rewrite run_bind in Ht.
  destruct (run (SimplifyPort.decl.Cost_metrics.notify_removed op
                   (SimplifyPort.env.Upwards_acc.cost_metrics
                      (ua_text X uacc))) n s) as [cm s2 | |];
    try discriminate.
  rewrite run_ret in Ht. inversion Ht as [[H0 H1]]. exists cm. exact H0.
Qed.

(* At every choice of the clauses at a direct call: the proof that
   the theorem below had, with the names of the choice at [D]. *)
Theorem simplify_invalid_up_correct_gen : simplify_invalid_up_correct_gen_statement.
Proof.
  unfold simplify_invalid_up_correct_gen_statement, correct_up_case_gen,
    up_case,
    up_at.
  intros D starts Rs Xs Ss Gs Us Ws Is Iu Ps PRp PRt good HE HI HT HP HF f _ w
    se uacc ar n s
    out s' Hok Hpre Hrun.
  unfold up_pre in Hpre.
  destruct Hpre as (Hh & [_ Hinv] & Hdata & _ & Hacc & _ & _ & Hnames).
  destruct Hh as [Hhse Hhu].
  change (held (record_states starts) s se) in Hhse.
  change (held (record_states starts) s uacc) in Hhu.
  unfold is_invalid in Hinv. rewrite Hinv in Hdata. cbn in Hdata.
  destruct Hdata as (inv & removed & cold & Hparts).
  destruct (HP s se _ inv removed cold Hok Hhse Hparts) as [Hhi Hhr].
  pose proof (inv_Lr starts) as Lr.
  destruct f as [| g].
  { cbn in Hrun. discriminate. }
  cbn [SimplifyPort.Simplify_expr.rebuild_expr] in Hrun.
  rewrite (match_t_parts _ (HE s)) in Hrun. rewrite Hparts in Hrun.
  destruct g as [| g'].
  { cbn in Hrun. discriminate. }
  cbn beta iota zeta delta [SimplifyPort.Simplify_expr.rebuild_terminator]
    in Hrun.
  rewrite (text_eb_rebuild_invalid _ (HT s)) in Hrun.
  rewrite run_bind in Hrun.
  pose proof (inv_keeps_create_invalid starts inv n s Hok Hhi) as Kc.
  pose proof (fun s0 => re_create_invalid _ (HT s0) inv n s) as Hci.
  unfold wp, ends in Kc, Hci.
  destruct (run (SimplifyPort.decl.Rebuilt_expr.create_invalid inv) n s)
    as [re sA | |] eqn:Ec; try discriminate.
  destruct Kc as (HokA & HreA & GA & StA).
  cbn beta in Hrun. rewrite run_bind in Hrun.
  assert (HhA : held (record_states starts) sA (removed, uacc))
    by (split; [exact (held_later _ s sA _ Hhr GA)
               | exact (held_later _ s sA _ Hhu GA)]).
  pose proof (inv_keeps_notify_removed starts removed uacc n sA HokA HhA)
    as Kn.
  unfold wp, ends in Kn.
  destruct (run (SimplifyPort.decl.Upwards_acc.notify_removed removed uacc)
              n sA) as [uacc1 sB | |] eqn:En; try discriminate.
  destruct Kn as (HokB & Hu1 & GB & StB).
  rewrite run_bind in Hrun.
  assert (Hc : exists (re' : SimplifyPort.decl.Rebuilt_expr.t)
                 (sC : ocaml_state),
             ok (record_states starts) sC
             /\ SimplifyStatesSpec.stays (record_states starts) sB sC
             /\ grows (record_states starts) sB sC
             /\ held (record_states starts) sC re'
             /\ (rebuilt_reads (Xs sC) re FlambdaModel.Invalid ->
                 rebuilt_reads (Xs sC) re' FlambdaModel.Invalid)
             /\ run (ar re' uacc1) n sC = Returned out s').
  { destruct cold.
    - pose proof (inv_keeps_mark_as_cold starts re n sB HokB
                    (held_later _ sA sB _ HreA GB)) as Km.
      pose proof (fun s0 H =>
                    SimplifyExprInlineContractsSpec.re_mark_as_cold _ _ _ _
                      (HI s0) re FlambdaModel.Invalid H n sB) as Hmc.
      unfold wp, ends in Km, Hmc.
      destruct (run (SimplifyPort.decl.Rebuilt_expr.mark_as_cold re) n sB)
        as [re' sC | |] eqn:Em; try discriminate.
      destruct Km as (HokC & HreC & GC & StC).
      exists re', sC. split; [exact HokC |]. split; [exact StC |].
      split; [exact GC |]. split; [exact HreC |].
      split; [exact (Hmc sC) | exact Hrun].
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
  destruct (notify_removed_text (Xs sC) removed uacc uacc1 n sA sB (HT sC) En)
    as [cm Hcm].
  destruct (HF s sC uacc Hok St0C Hhu)
    as (Fue & Fcr & Ffr & Fnames & Facc).
  exists sC, re', uacc1.
  split; [exact HokC |]. split; [exact St0C |].
  split; [| exact HrunC].
  unfold up_post.
  split; [split; [exact HreC | exact (held_later _ sB sC _ Hu1 GC)] |].
  split.
  { rewrite <- Fue. unfold ue_of. rewrite Hcm. reflexivity. }
  split.
  { rewrite <- Fcr. rewrite Hcm. reflexivity. }
  split.
  { rewrite <- Ffr. rewrite Hcm. reflexivity. }
  exists FlambdaModel.Invalid. rewrite Hinv.
  split; [exact (Hreads (Hci sC)) |].
  split; [exact (wrong_rebuilt good (uw_tenv w) (uw_after w) _ _
                   (invalid_wrong good (uw_tenv w))) |].
  split.
  { pose proof (Facc Hacc) as Hacc'. unfold the_acc_ok in Hacc' |- *.
    rewrite Hcm. exact Hacc'. }
  cbn [FlambdaBindersSpec.free_variables_of_expr]. rewrite app_nil_r.
  pose proof (Fnames (uw_names w) Hnames) as Hn.
  unfold uacc_names in *. rewrite Hcm. exact Hn.
Qed.

(* At [D_none], the theorem above. *)
Theorem simplify_invalid_up_correct : simplify_invalid_up_correct_statement.
Proof. exact (simplify_invalid_up_correct_gen D_none). Qed.

(* At every choice of the clauses at a direct call: the proof that
   the theorem below had, with the names of the choice at [D]. *)
Theorem simplify_invalid_down_correct_gen : simplify_invalid_down_correct_gen_statement.
Proof.
  unfold simplify_invalid_down_correct_gen_statement, correct_down_case_gen,
    down_case, down_at.
  intros D starts Rs Xs Ss Gs Us Ws Is Iu Ps PRp PRt good HL Hfol f _ w dacc
    expr k n s out
    s'
    Hok Hpre Hrun.
  unfold down_pre in Hpre.
  destruct Hpre as (Hh & [_ Hinv] & Hreads & _ & _ & Huses & _).
  destruct Hh as [Hhd Hhe].
  unfold is_invalid in Hinv.
  unfold the_reads_gen in Hreads.
  apply (gfp_unfold _ _ (SimplifyExprGeneralChoiceProofs.reads_step_gen_monotone
    _ _ Rs Xs Ss Gs)) in Hreads.
  rewrite Hinv in Hreads. cbn in Hreads.
  unfold descr_then, later_ok, if_returns_okp in Hreads.
  pose proof (inv_Lr starts) as Lr.
  destruct f as [| f0].
  { cbn in Hrun. discriminate. }
  cbn [SimplifyPort.Simplify_expr.simplify_expr] in Hrun.
  rewrite run_bind in Hrun.
  pose proof (Hreads n s Hok (stays_refl _ Lr s) Hhe) as Hd.
  pose proof (inv_keeps_descr starts expr n s Hok Hhe) as Kd.
  unfold wp, ends in Hd, Kd.
  destruct (run (SimplifyPort.decl.Flambda.Expr.descr expr) n s)
    as [d s1 | e1 s1 |] eqn:Ed; try discriminate.
  destruct Hd as [m0 ->].
  destruct Kd as (Hok1 & _ & G1 & St1).
  cbn beta iota in Hrun.
  rewrite run_bind in Hrun.
  pose proof (inv_held_message starts m0 s1 Hok1) as Hm.
  pose proof (inv_keeps_simplified_invalid starts
                (SimplifyPort.decl.Flambda.Invalid.Message m0) n s1 Hok1 Hm)
    as Ks.
  unfold wp, ends in Ks.
  destruct (run
              (SimplifyPort.decl.Simplified_expr.simplified_invalid
                 (SimplifyPort.decl.Flambda.Invalid.Message m0)) n s1)
    as [se s2 | e2 s2 |] eqn:Es; try discriminate.
  destruct Ks as (Hok2 & Hse & G2 & St2).
  pose proof (SimplifyLetDownSpec.se_simplified_invalid _ (HL s2)
                (SimplifyPort.decl.Flambda.Invalid.Message m0) n s1) as Hsi.
  unfold wp, ends in Hsi. rewrite Es in Hsi.
  exists s2, dacc, se.
  assert (St02 : SimplifyStatesSpec.stays (record_states starts) s s2)
    by exact (stays_trans _ Lr s s1 s2 St1 St2).
  split; [exact Hok2 |]. split; [exact St02 |].
  split; [| exact Hrun].
  unfold down_post. split.
  - split; [| exact Hse].
    exact (held_later _ s1 s2 dacc (held_later _ s s1 dacc Hhd G1) G2).
  - exists FlambdaModel.Invalid. rewrite Hinv.
    split; [exact (FlambdaAlphaSpec.Alpha_refl FlambdaModel.Invalid) |].
    split.
    + intros k0 Hk0. exists []. split; [| split].
      * exact (Hfol s s2 dacc k0 (dw_old w k0) Hok St02 (conj Hhd Hk0)
                 (Huses k0)).
      * apply invalid_exits_shown_all.
      * constructor.
    + split; [exact I |].
      cbn. exact Hsi.
Qed.

(* At [D_none], the theorem above. *)
Theorem simplify_invalid_down_correct : simplify_invalid_down_correct_statement.
Proof. exact (simplify_invalid_down_correct_gen D_none). Qed.
