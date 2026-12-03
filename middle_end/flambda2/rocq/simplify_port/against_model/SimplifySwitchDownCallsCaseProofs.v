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


(* THE PROOF OF THE STATEMENT OF SimplifySwitchDownCallsCaseSpec.v, from
   the walk of SimplifySwitchDownCallsProofs.v.

   WHAT IS PROVED. [simplify_switch_down_calls_of_apply_cont]: the
   statement [apply_cont_down_states_statement]
   (SimplifyApplyContDownCallsSpec.v) gives
   [simplify_switch_down_calls_statement]; and
   [simplify_switch_down_calls]: that statement, from it and the proof
   [apply_cont_down_states] (SimplifyApplyContDownCallsProofs.v).

   HOW. The proof of [simplify_switch_down_correct_gen]
   (SimplifySwitchCorrectProofs.v) at the landed choice, with the walk in
   the form of the states ([switch_down_states_of_apply_cont]) in the
   place of the walk of one reading and of the walk owed
   [switch_text_keeps]: the rest given to the walk answers what it is
   given, with the state after, as [answer_pair] does. AT THE LANDED
   CHOICE: that theorem is of every choice [D] of the clauses at a direct
   call; here no [D] is introduced, and where its proof has the names of
   the choice at [D] ([correct_down_case_gen], [the_reads_gen],
   [reads_step_gen_monotone], [reads_step_gen], [reads_clause_gen],
   [the_asks_gen], [asks_step_gen_monotone], [asks_step_gen],
   [asks_clause_gen]) this one has the landed names
   ([correct_down_case], [the_reads], [reads_step_monotone],
   [reads_step], [reads_clause], [the_asks], [asks_step_monotone],
   [asks_step], [asks_clause]). So it is the proof that
   [simplify_switch_down_correct] had before that theorem was made the
   instance of the other at [D_none], the choice that picks no call.

   WHAT IS ASSUMED: the premises of the statement. What Print
   Assumptions prints for it are names that the port declares.

   This file follows no file of the compiler. *)

From Stdlib Require Import ZArith List Sorting Lia.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.Simplify_switch_expr SimplifyPort.Simplify_expr.
From SimplifyPortAgainstModel Require Import FlambdaPortIntArithInvalidSpec
  FlambdaPortIntArithInvalidProofs SimplifyTactics SimplifyReadingsSpec
  SimplifyExprReadingsSpec SimplifyExprContractsSpec SimplifyApplyContSpec
  SimplifyApplyContProofs SimplifySwitchReadingsSpec
  SimplifySwitchContractsSpec.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaValueSpec FlambdaSemanticsSpec FlambdaClosuresSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaBindingTime FlambdaTypingEnv
  FlambdaTypingEnvSpec FlambdaTypingEnvKindedSpec FlambdaMeetSpec
  FlambdaSimplifySwitchProofs FlambdaMeetKeepsSpec.
From SimplifyPortAgainstModel Require Import FlambdaModelExitsSpec
  SimplifyTypingEnvContractsSpec SimplifySwitchSpec SimplifySimpleProofs
  SimplifySwitchProofs SimplifySwitchWithinSpec SimplifySwitchWithinProofs.
From SimplifyPortAgainstModel Require Import SimplifyStatesSpec
  SimplifyCodesSpec SimplifyCodesDecl SimplifyReachedSpec
  SimplifyReachedProofs SimplifyHeldLawsSpec SimplifyHeldLawsProofs
  SimplifyDeclCallsSpec SimplifyTextCallsSpec SimplifyListTactics
  SimplifyStatesProofs SimplifyExprCorrectProofs
  SimplifyApplyContCorrectProofs SimplifySwitchCorrectSpec
  SimplifySwitchCorrectProofs.
From SimplifyPortAgainstModel Require SimplifyApplyClausesSpec.
From SimplifyPortAgainstModel Require Import SimplifySwitchDownCallsSpec
  SimplifyApplyContDownCallsSpec SimplifySwitchDownCallsProofs
  SimplifySwitchDownCallsCaseSpec.
Import ListNotations.
Import SimplifyPort.Port_monad SimplifyPort.Kit_laws.

Local Abbreviation URW := SimplifyApplyClausesSpec.uses_read_wide.

Lemma simplify_switch_down_calls_of_apply_cont :
  apply_cont_down_states_statement -> simplify_switch_down_calls_statement.
Proof.
  intros Hacd starts R X S Gs Us Ws Is Iu Ps PRp PRt good T C Ap Sd Acc L Sw
    Hnm Hfr Hfl Hrev F Hsv Hkept Htext Htf SK Hupd Hbh Hparts Hcalls.
  unfold correct_down_case, down_case, down_at.
  intros f _ w dacc expr k n s out s' Hok Hpre Hrun.
  pose proof (ac_Lr starts) as Lr.
  unfold down_pre in Hpre.
  destruct Hpre as (Hh & [_ Hsw] & Hreads & Hacc & Hfit & Huses & Hasks).
  destruct Hh as [Hhd Hhe].
  change (held (record_states starts) s dacc) in Hhd.
  change (held (record_states starts) s expr) in Hhe.
  unfold is_switch in Hsw. destruct Hsw as (s_m & arms_m & Hem).
  unfold the_reads in Hreads.
  apply (gfp_unfold _ _ (reads_step_monotone _ _ _ _ _)) in Hreads.
  rewrite Hem in Hreads.
  unfold reads_step, reads_clause in Hreads. cbn beta iota zeta in Hreads.
  unfold the_asks in Hasks.
  apply (gfp_unfold _ _ (asks_step_monotone _ _ _ _ _ _)) in Hasks.
  rewrite Hem in Hasks.
  unfold asks_step, asks_clause, asks_switch in Hasks.
  cbn beta iota zeta in Hasks.
  unfold descr_then, later_ok, if_returns_okp in Hreads, Hasks.
  destruct f as [| f0].
  { cbn in Hrun. discriminate. }
  cbn [SimplifyPort.Simplify_expr.simplify_expr] in Hrun.
  rewrite run_bind in Hrun.
  pose proof (Hreads n s Hok (stays_refl _ Lr s) Hhe) as Hd.
  pose proof (Hasks n s Hok (stays_refl _ Lr s) Hhe) as Ha.
  pose proof (k_descr starts expr n s Hok Hhe) as Kd.
  unfold wp, ends in Hd, Ha, Kd.
  destruct (run (SimplifyPort.decl.Flambda.Expr.descr expr) n s)
    as [d s1 | e1 s1 |] eqn:Ed; try discriminate.
  destruct Hd as (sw & -> & Hswr).
  destruct (Ha sw eq_refl)
    as (Hnoext & Hmem & Hkind & Hargs & Harity & Hrunok).
  destruct Kd as (Hok1 & Hdh & G1 & St1).
  pose proof (h_switch_of_descr starts s1 sw Hok1 Hdh) as Hswh.
  pose proof (held_later _ s s1 dacc Hhd G1) as Hhd1.
  cbn beta iota in Hrun.
  rewrite <- run_bind_ret in Hrun.
  rewrite (Htext dacc sw k n s1) in Hrun.
  assert (Hac :
            forall (d0 : DA.t) (ac : SimplifyPort.decl.Apply_cont_expr.t)
              (k0 : SimplifyPort.decl.Simplify_common.down_to_up
                      SimplifyPort.decl.Simplified_expr.t)
              (n0 : nat) (s0 : ocaml_state),
              run (SimplifyPort.decl.Simplify_apply_cont_expr
                     .simplify_apply_cont d0 ac k0) n0 s0
              = run (SimplifyPort.Simplify_apply_cont_expr.simplify_apply_cont
                       d0 ac k0) n0 s0).
  { intros d0 ac k0 n0 s0. rewrite <- run_bind_ret.
    exact (SimplifySwitchContractsSpec.text_simplify_apply_cont _ _ _ Sw
             d0 ac k0 n0 s0). }
  rewrite (switch_text_factor Hac dacc sw k n s1), run_bind in Hrun.
  destruct (kept_true_has_premises R X S dacc sw)
    as (Hrefl & Htrans & Hrec & Hmap & Hwd & Hspec).
  pose (Q := fun (s0 : ocaml_state)
                 (p : SimplifyPort.decl.Simplified_expr.t * DA.t)
                 (s2 : ocaml_state) =>
               ((forall k0 : SimplifyPort.decl.Continuation.t,
                   exists new,
                     URW R X (snd p) k0 (new ++ dw_old w k0)
                     /\ FlambdaModelExitsSpec.exits_shown_all good (dw_tenv w)
                          (FlambdaModel.Switch s_m arms_m) (cont_of X k0)
                          (dw_metadata_of w k0) new
                     /\ SimplifyExprFormsSpec.uses_know (dw_tenv w) new)
                /\ switch_described R X S good (dw_tenv w) s_m arms_m (fst p))
               /\ ok (record_states starts) s2
               /\ held (record_states starts) s2 (snd p, fst p)
               /\ stays (record_states starts) s0 s2).
  pose proof
    (switch_down_states_of_apply_cont Hacd starts R X S good T C Ap Sd Acc L
       Sw Hnm Hfr Hfl Hrev F Hsv Hkept Htf SK Hupd Hbh Hparts Q dacc sw s_m
       arms_m (dw_tenv w) (dw_old w) (dw_metadata_of w) answer_pair
       (fun _ _ => True) Hrefl Htrans Hrec Hmap Hwd Hspec Hacc Hfit Hnoext
       Hswr Hmem Hkind Hargs Huses Harity Hrunok s1 Hok1 (conj Hhd1 Hswh)
       (Hcalls s1 dacc sw (dw_tenv w) Hok1 (conj Hhd1 Hswh) Hacc))
    as Hc.
  assert (Hrest :
            forall (s2 : ocaml_state) (dacc' : DA.t)
              (se : SimplifyPort.decl.Simplified_expr.t) (n0 : nat),
              ok (record_states starts) s2 ->
              stays (record_states starts) s1 s2 ->
              held (record_states starts) s2 (dacc', se) ->
              (forall k0 : SimplifyPort.decl.Continuation.t,
                 exists new,
                   URW R X dacc' k0 (new ++ dw_old w k0)
                   /\ FlambdaModelExitsSpec.exits_shown_all good (dw_tenv w)
                        (FlambdaModel.Switch s_m arms_m) (cont_of X k0)
                        (dw_metadata_of w k0) new
                   /\ SimplifyExprFormsSpec.uses_know (dw_tenv w) new) ->
              True ->
              switch_described R X S good (dw_tenv w) s_m arms_m se ->
              wp (answer_pair dacc' se) (Q s1) any_exn n0 s2).
  { intros s2 dacc' se n0 Hok2 Hst2 Hh2 Hu _ Hdat. unfold answer_pair.
    apply wp_ret. unfold Q. cbn [fst snd].
    split; [split; [exact Hu | exact Hdat] | ].
    split; [exact Hok2 | split; [ | exact Hst2]].
    destruct Hh2 as [Hh2a Hh2b]. split; assumption. }
  specialize (Hc Hrest n).
  unfold wp, ends in Hc.
  destruct (run (SimplifyPort.Simplify_switch_expr.simplify_switch dacc sw
                   answer_pair) n s1)
    as [[se dacc1] s2 | e2 s2 |] eqn:Et; try discriminate.
  destruct Hc as ((Hcu & Hcd) & Hok2 & Hh2 & St12).
  cbn [fst snd] in Hcu, Hcd, Hh2, Hrun.
  exists s2, dacc1, se.
  split; [exact Hok2 |].
  split; [exact (stays_trans _ Lr s s1 s2 St1 St12) |].
  split; [| exact Hrun].
  unfold down_post. split; [exact Hh2 |].
  exists (FlambdaModel.Switch s_m arms_m). rewrite Hem.
  split; [exact (FlambdaAlphaSpec.Alpha_refl _) |].
  split; [| split; [exact I | exact Hcd]].
  intros k0 _. exact (Hcu k0).
Qed.

Print Assumptions simplify_switch_down_calls_of_apply_cont.

(* THE STATEMENT, with the proof of the way down of an [Apply_cont]. *)
From SimplifyPortAgainstModel Require SimplifyApplyContDownCallsProofs.

Theorem simplify_switch_down_calls : simplify_switch_down_calls_statement.
Proof.
  exact (simplify_switch_down_calls_of_apply_cont
           SimplifyApplyContDownCallsProofs.apply_cont_down_states).
Qed.
Print Assumptions simplify_switch_down_calls.
