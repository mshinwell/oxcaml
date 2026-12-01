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

(* The proofs of the statements of SimplifyApplyUpCorrectSpec.v. The
   walk of [rebuild_expr] at a simplified call, through the text of
   [rebuild_apply] of Simplify_apply_expr.v, run by run.

   This file follows no file of the compiler. *)

From Stdlib Require Import ZArith List Lia.
From OxCamlFlambda2 Require FlambdaModel FlambdaBindersSpec.
From OxCamlFlambda2Types Require FlambdaTypingEnv.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.Simplify_apply_expr SimplifyPort.Simplify_expr.
From SimplifyPort.decl Require Continuation Simplified_expr
  Simplify_apply_expr Simplify_common Expr_builder Upwards_acc
  Rebuilt_expr Removed_operations Apply_cont_rewrite_id Flambda_arity.
From SimplifyPortAgainstModel Require Import SimplifyCodesSpec
  SimplifyCodesDecl SimplifyReachedSpec SimplifyReachedProofs
  SimplifyHeldLawsSpec SimplifyHeldLawsProofs SimplifyDeclCallsSpec
  SimplifyTextCallsSpec SimplifyListTactics SimplifyStatesProofs
  FlambdaModelExitsSpec FlambdaModelCallsSpec FlambdaModelCallsProofs
  SimplifyApplyUpCorrectSpec.
From SimplifyPortAgainstModel Require SimplifyExprCorrectSpec
  SimplifyExprCorrectProofs.
Import ListNotations.

(* ======================================================================== *)
(* 1. Helpers                                                               *)
(* ======================================================================== *)

(* Split each fact [held] of a [Some] in the context. *)
Ltac held_unsome :=
  repeat match goal with
  | H : held ?St ?s (Some ?a) |- _ =>
      let ta := type of a in let ca := decl_code ta in
      apply (proj1 (held_some_at St ca s a)) in H
  end.

Ltac hs L := held_split L; held_unsome; held_solve L.

Lemma run_bind_ret_up {A : Type} (m : M A) (n : nat) (s : ocaml_state) :
  run (bind m (fun a => ret a)) n s = run m n s.
Proof.
  rewrite run_bind. destruct (run m n s); reflexivity.
Qed.

Section Keeps.
  Variable starts : run_start -> Prop.
  #[local] Abbreviation St := (record_states starts).

  Lemma up_Lr : stays_laws St.
  Proof.
    exact
      (reached_stays_laws list_of_record (simplify_start starts)
         (simplify_seed starts)).
  Qed.

  Lemma up_keeps_update_exn (uacc : SimplifyPort.decl.Upwards_acc.t)
      (id : SimplifyPort.decl.Apply_cont_rewrite_id.t)
      (apply : SimplifyPort.decl.Apply_expr.t) :
    call_keeps St (uacc, id, apply)
      (SimplifyPort.decl.Simplify_common.update_exn_continuation_extra_args
         uacc id apply).
  Proof.
    keeps_by
      (mk_call _ _
         (fun p =>
            SimplifyPort.decl.Simplify_common
              .update_exn_continuation_extra_args (F (F p)) (S (F p)) (S p)))
      (uacc, id, apply) using (in_list calls_Simplify_common).
  Qed.

  Lemma up_keeps_unarize (a : SimplifyPort.decl.Flambda_arity.t_Complex) :
    call_keeps St a (SimplifyPort.decl.Flambda_arity.unarize_t a).
  Proof.
    keeps_by
      (mk_call _ _ (fun p => SimplifyPort.decl.Flambda_arity.unarize_t p))
      a using (in_list calls_Flambda_arity).
  Qed.

  Lemma up_keeps_rewrite_apply (uacc : SimplifyPort.decl.Upwards_acc.t)
      (uid : option SimplifyPort.decl.Apply_cont_rewrite_id.t)
      (is_cold : bool) (arity : SimplifyPort.decl.Flambda_arity.t_Unarized)
      (apply : SimplifyPort.decl.Apply_expr.t) :
    call_keeps St (uacc, uid, is_cold, arity, apply)
      (SimplifyPort.decl.Expr_builder.rewrite_fixed_arity_apply uacc uid
         is_cold arity apply).
  Proof.
    keeps_by
      (mk_call _ _
         (fun p =>
            SimplifyPort.decl.Expr_builder.rewrite_fixed_arity_apply
              (F (F (F (F p)))) (S (F (F (F p)))) (S (F (F p))) (S (F p))
              (S p)))
      (uacc, uid, is_cold, arity, apply) using (in_list calls_Expr_builder).
  Qed.

  Lemma up_keeps_mark_as_cold (re : SimplifyPort.decl.Rebuilt_expr.t) :
    call_keeps St re (SimplifyPort.decl.Rebuilt_expr.mark_as_cold re).
  Proof.
    keeps_by
      (mk_call _ _ (fun p => SimplifyPort.decl.Rebuilt_expr.mark_as_cold p))
      re using (in_list calls_Rebuilt_expr).
  Qed.

  Lemma up_keeps_notify_removed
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
End Keeps.

(* ======================================================================== *)
(* 2. The theorem                                                           *)
(* ======================================================================== *)

(* A mask that keeps every element, as long as the list, keeps it. *)
Lemma keep_all_true {A : Type} (mask : list bool) (l : list A) :
  Forall (fun b => b = true) mask -> length mask = length l ->
  FlambdaUnusedParamsSpec.keep mask l = l.
Proof.
  revert l. induction mask as [| b mask IH]; intros l Hall Hlen.
  - destruct l; [reflexivity | discriminate].
  - destruct l as [| a l]; [discriminate |].
    inversion Hall as [| ? ? Hb Hrest]; subst.
    cbn. f_equal. apply IH; [exact Hrest |]. cbn in Hlen. lia.
Qed.

Theorem apply_up_general : apply_up_general_statement.
Proof.
  unfold apply_up_general_statement, up_case, up_at.
  intros starts R X S Wks U W I good covered uses_of kept reads asks
    answers_of answers_ok asks_up acc_ok AU SE Hdata Hasks Hans Hacc f _ w se
    uacc ar n s out s' Hok Hpre Hrun.
  pose proof (up_Lr starts) as Lr.
  unfold up_pre in Hpre.
  destruct Hpre
    as (Hh & [_ [ap_m Hem]] & Hdat & Hask & Hacc0 & Hans0 & _ & Hnames).
  rewrite Hem in Hdat, Hask. cbn [term_data] in Hdat.
  apply Hdata in Hdat. apply Hasks in Hask. apply Hans in Hans0.
  destruct Hdat as (sa0 & ap'_m & Hp0 & Hcr & Hcas & Hkeq & Hexeq).
  destruct Hask as (sa & removed & cold & id & Hparts & Huse
                    & (k & Hk & Hstk & Hspec) & (h & Hhk & Hsth) & Hreb).
  rewrite Hparts in Hp0. cbn [fst] in Hp0.
  injection Hp0 as Esa. subst sa0.
  destruct Hans0 as [handler_of Hrel].
  destruct Hh as [Hhse Hhu].
  change (held (record_states starts) s se) in Hhse.
  change (held (record_states starts) s uacc) in Hhu.
  destruct (au_parts_held _ _ _ _ _ AU s se _ sa removed cold Hok Hhse Hparts)
    as [Hhsa Hhrm].
  destruct f as [| g].
  { cbn in Hrun. discriminate. }
  cbn [SimplifyPort.Simplify_expr.rebuild_expr] in Hrun.
  rewrite (SimplifyExprFormsSpec.match_t_parts _ SE) in Hrun.
  rewrite Hparts in Hrun.
  destruct g as [| g'].
  { cbn in Hrun. discriminate. }
  cbn beta iota zeta delta [SimplifyPort.Simplify_expr.rebuild_terminator]
    in Hrun.
  rewrite <- run_bind_ret_up in Hrun.
  rewrite (au_text_rebuild_apply _ _ _ _ _ AU sa uacc _ n s) in Hrun.
  unfold SimplifyPort.Simplify_apply_expr.rebuild_apply in Hrun.
  destruct sa as [apply use_id exn_id rarity cold'].
  cbn [SimplifyPort.decl.Simplified_expr.apply
       SimplifyPort.decl.Simplified_expr.use_id
       SimplifyPort.decl.Simplified_expr.exn_cont_use_id
       SimplifyPort.decl.Simplified_expr.result_arity] in Huse, Hhsa, Hcr.
  subst use_id.
  cbv beta iota zeta in Hrun.
  (* [update_exn_continuation_extra_args] *)
  rewrite run_bind in Hrun.
  assert (Hx1 : held (record_states starts) s (uacc, exn_id, apply))
    by hs Lr.
  pose proof (up_keeps_update_exn starts uacc exn_id apply n s Hok Hx1)
    as K1.
  pose proof (au_update_exn _ _ _ _ _ AU uacc exn_id apply n s Hok Hx1) as C1.
  unfold wp, ends in K1, C1.
  destruct (run (SimplifyPort.decl.Simplify_common
                   .update_exn_continuation_extra_args uacc exn_id apply)
              n s) as [a1 s1 | e1 s1 |] eqn:E1;
    try discriminate.
  destruct K1 as (Hok1 & Ha1 & G1 & St1).
  assert (Ea1 : a1 = apply).
  { apply (C1 s ap'_m h (stays_refl _ Lr s) Hcr).
    - rewrite Hexeq. exact Hhk.
    - exact (proj1 (proj2 Hsth)). }
  subst a1.
  rewrite run_bind, run_ret in Hrun.
  rewrite run_bind in Hrun.
  rewrite run_bind in Hrun.
  (* [Flambda_arity.unarize_t] *)
  pose proof (up_keeps_unarize starts rarity n s1 Hok1
                ltac:(hs Lr)) as K2.
  unfold wp, ends in K2.
  destruct (run (SimplifyPort.decl.Flambda_arity.unarize_t rarity) n s1)
    as [ar1 s2 | e2 s2 |] eqn:E2; try discriminate.
  destruct K2 as (Hok2 & Har1 & G2 & St2).
  (* [EB.rewrite_fixed_arity_apply] *)
  assert (Hx3 : held (record_states starts) s2
                  (uacc, Some id, cold', ar1, apply))
    by hs Lr.
  pose proof (up_keeps_rewrite_apply starts uacc (Some id) cold' ar1 apply n
                s2 Hok2 Hx3) as K3.
  pose proof (au_rewrite_apply _ _ _ _ _ AU uacc id cold' ar1 apply n s2 Hok2
                Hx3) as C3.
  unfold wp, ends in K3, C3.
  destruct (run (SimplifyPort.decl.Expr_builder.rewrite_fixed_arity_apply
                   uacc (Some id) cold' ar1 apply) n s2)
    as [[u3 re3] s3 | e3 s3 |] eqn:E3; try discriminate.
  destruct K3 as (Hok3 & [Hu3 Hre3] & G3 & St3).
  change (held (record_states starts) s3 u3) in Hu3.
  change (held (record_states starts) s3 re3) in Hre3.
  assert (St02 : SimplifyStatesSpec.stays (record_states starts) s s2)
    by exact (stays_trans _ Lr s s1 s2 St1 St2).
  assert (Hrs : return_stays X W uacc k).
  { destruct Hstk as [H | (mask & H1 & H2 & _)];
      [left; exact H | right; exists mask; split; assumption]. }
  destruct (C3 s ap'_m k h St02 Hcr
              ltac:(rewrite Hkeq; exact Hk) Hrs Hspec
              ltac:(rewrite Hexeq; exact Hhk) Hsth Hreb)
    as (Hrd3 & Hue3 & Hcr3 & Hsame3 & Hnm3).
  cbn [fst snd] in *.
  cbv beta iota in Hrun.
  (* [UA.notify_removed] *)
  rewrite run_bind in Hrun.
  assert (Hx4 : held (record_states starts) s3 (removed, u3)).
  { split; [| exact Hu3].
    exact (held_later _ s2 s3 _
             (held_later _ s1 s2 _ (held_later _ s s1 _ Hhrm G1) G2) G3). }
  pose proof (up_keeps_notify_removed starts removed u3 n s3 Hok3 Hx4)
    as K4.
  pose proof (au_notify_removed _ _ _ _ _ AU removed u3 n s3) as C4.
  unfold wp, ends in K4, C4.
  destruct (run (SimplifyPort.decl.Upwards_acc.notify_removed removed u3)
              n s3) as [u4 s4 | e4 s4 |] eqn:E4; try discriminate.
  destruct K4 as (Hok4 & Hu4 & G4 & St4).
  destruct C4 as [cm Hcm].
  rewrite run_bind in Hrun.
  (* [RE.mark_as_cold] where the call is cold *)
  assert (Hc : exists (re' : SimplifyPort.decl.Rebuilt_expr.t)
                 (s5 : ocaml_state),
             ok (record_states starts) s5
             /\ SimplifyStatesSpec.stays (record_states starts) s4 s5
             /\ grows (record_states starts) s4 s5
             /\ held (record_states starts) s5 re'
             /\ SimplifyExprUpReadingsSpec.rebuilt_reads X re'
                  (FlambdaModel.Apply ap'_m)
             /\ run (ar re' u4) n s5 = Returned out s').
  { destruct cold.
    - pose proof (up_keeps_mark_as_cold starts re3 n s4 Hok4
                    (held_later _ s3 s4 _ Hre3 G4)) as K5.
      pose proof (au_mark_as_cold _ _ _ _ _ AU re3 _ Hrd3 n s4) as C5.
      unfold wp, ends in K5, C5.
      destruct (run (SimplifyPort.decl.Rebuilt_expr.mark_as_cold re3) n s4)
        as [re5 s5 | e5 s5 |] eqn:E5; try discriminate.
      destruct K5 as (Hok5 & Hre5 & G5 & St5).
      exists re5, s5. split; [exact Hok5 |]. split; [exact St5 |].
      split; [exact G5 |]. split; [exact Hre5 |].
      split; [exact C5 | exact Hrun].
    - rewrite run_ret in Hrun.
      exists re3, s4. split; [exact Hok4 |].
      split; [exact (stays_refl _ Lr s4) |].
      split; [exact (grows_refl _ s4) |].
      split; [exact (held_later _ s3 s4 _ Hre3 G4) |].
      split; [exact Hrd3 | exact Hrun]. }
  destruct Hc as (re5 & s5 & Hok5 & St5 & G5 & Hre5 & Hrd5 & Hrun5).
  assert (St05 : SimplifyStatesSpec.stays (record_states starts) s s5).
  { apply (stays_trans _ Lr s s4 s5); [| exact St5].
    apply (stays_trans _ Lr s s3 s4); [| exact St4].
    exact (stays_trans _ Lr s s2 s3 St02 St3). }
  exists s5, re5, u4.
  split; [exact Hok5 |]. split; [exact St05 |].
  split; [| exact Hrun5].
  unfold up_post.
  split; [split; [exact Hre5 | exact (held_later _ s4 s5 _ Hu4 G5)] |].
  split.
  { unfold SimplifyExprUpReadingsSpec.ue_of. rewrite Hcm. cbn.
    rewrite Hue3. reflexivity. }
  split.
  { rewrite Hcm. cbn. exact Hcr3. }
  exists (FlambdaModel.Apply ap'_m).
  split; [exact Hrd5 |].
  split.
  { rewrite Hem.
    apply (apply_rebuilt_as good (uw_tenv w) (uw_after w) ap_m ap'_m Hcas).
    intros vars statics hp rd valuation w0 Hst Hcl Hrange Hex.
    destruct (apply_leaves_by ap_m vars statics hp rd w0 Hcl Hex)
      as [Ec | Ec].
    - destruct (Hrel k vars w0 (FlambdaModelExitsSpec.Leaves w0)
                  ltac:(rewrite Ec; symmetry; exact Hk))
        as (H1 & _ & H3 & _).
      destruct Hstk as [Hstk | (mask & Hsd & Hall & Hlen & Hne)].
      + apply (proj2 (H1 Hstk)). intros _. reflexivity.
      + apply (proj2 (H3 mask Hsd)). intros _. f_equal.
        pose proof (apply_returns_kinds ap_m vars statics hp rd w0 Hcl Hne
                      Hex Ec) as Hkinds.
        destruct w0 as [c0 vs0 st0 hp0 rd0].
        unfold FlambdaModelExitsSpec.world_kept,
          FlambdaUnusedParamsSpec.keep_all_or.
        cbn [FlambdaExitWorldSpec.exit_cont FlambdaExitWorldSpec.exit_values
             FlambdaExitWorldSpec.exit_statics FlambdaExitWorldSpec.exit_heap
             FlambdaExitWorldSpec.exit_reads] in *.
        rewrite (keep_all_true mask vs0 Hall); [reflexivity |].
        rewrite Hlen, <- Hkinds, length_map. reflexivity.
    - destruct (Hrel h vars w0 (FlambdaModelExitsSpec.Leaves w0)
                  ltac:(rewrite Ec; symmetry; exact Hhk)) as [H1 _].
      apply (proj2 (H1 Hsth)). intros _. reflexivity. }
  split.
  { apply (Hacc s s5 uacc u4 Hacc0).
    destruct Hsame3 as [Hl Hf]. unfold acc_same. rewrite Hcm. cbn.
    split; assumption. }
  unfold SimplifyExprUpReadingsSpec.uacc_names. rewrite Hcm. cbn.
  exact (Hnm3 (uw_names w) Hnames).
Qed.

Theorem simplify_apply_up_correct : simplify_apply_up_correct_statement.
Proof.
  unfold simplify_apply_up_correct_statement,
    SimplifyExprCorrectSpec.correct_up_case.
  intros starts R X S U W I good AU SE.
  apply (apply_up_general starts R X S
           (SimplifyExprCorrectSpec.the_work (record_states starts)
              (fun _ => R) (fun _ => X) good)
           U W I good SimplifyExprCorrectSpec.the_covered
           (SimplifyExprCorrectBaseSpec.the_uses_of (fun _ => R) (fun _ => X))
           SimplifyExprCorrectBaseSpec.the_kept
           (SimplifyExprCorrectSpec.the_reads (record_states starts)
              (fun _ => R) (fun _ => X) (fun _ => S))
           (SimplifyExprCorrectSpec.the_asks (record_states starts)
              (fun _ => R) (fun _ => X) (fun _ => S) good)
           (SimplifyExprCorrectSpec.the_answers_of (fun _ => R) (fun _ => X)
              (fun _ => U) (fun _ => W) (fun _ => I) good)
           SimplifyExprCorrectBaseSpec.the_answers_ok
           (SimplifyExprCorrectSpec.the_asks_up (record_states starts)
              (fun _ => R) (fun _ => X) (fun _ => S) (fun _ => U)
              (fun _ => W) (fun _ => I) good)
           (SimplifyExprCorrectBaseSpec.the_acc_ok (fun _ => X)) AU SE).
  - intros s tenv ap_m se H. exact H.
  - intros s uacc tenv se ap_m H.
    unfold SimplifyExprCorrectSpec.the_asks_up in H.
    exact (SimplifyExprCorrectProofs.gfp_unfold _ _
             (SimplifyExprCorrectProofs.asks_up_step_monotone _ _ _ _ _ _ _
                _)
             (s, uacc, tenv, se, FlambdaModel.Apply ap_m) H).
  - intros s uacc tenv after H.
    unfold SimplifyExprCorrectSpec.the_answers_of,
      SimplifyLetContUpClausesSpec.answers_related in H.
    destruct H as (handler_of & Hr & _). exists handler_of. exact Hr.
  - intros s s' u u' H [Hl Hf].
    unfold SimplifyExprCorrectBaseSpec.the_acc_ok in *.
    rewrite Hl, Hf. exact H.
Qed.
