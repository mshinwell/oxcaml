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

(* THE PROOFS OF THE TWO STATEMENTS OF SimplifyLetContBothUpSpec.v.
   [let_cont_up_run]: the steps of the proof of [let_cont_up]
   (SimplifyLetContUpProofs.v) from the data on, with the clause
   given: the calls of the way up ([rebuild_let_cont_calls]); the
   hypothesis of the induction at the handler and at the body; the
   model's rule of a [Let_cont] gone ([let_cont_through_rebuilt]).
   [let_cont_both_up]: the data of the term are of one of the two
   forms; the run of that form.

   This file follows no file of the compiler. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaValueSpec FlambdaSemanticsSpec FlambdaBindersSpec.
From OxCamlFlambda2Types Require Import FlambdaTypingEnv.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.Simplify_expr.
From SimplifyPort.decl Require Continuation Downwards_acc Flambda
  Simplified_expr Upwards_acc.
From SimplifyPortAgainstModel Require Import FlambdaModelExitsSpec
  FlambdaModelExitsProofs.
From SimplifyPortAgainstModel Require Import SimplifyExprInductionSpec
  SimplifyLetContRebuildCallsSpec SimplifyLetContRebuildCallsProofs
  SimplifyLetContKeptRebuildCallsSpec SimplifyLetContUpClausesSpec
  SimplifyLetContKeptUpClausesSpec SimplifyLetContKeptUpSpec
  SimplifyLetContKeptUpProofs SimplifyLetContBothUpSpec.
From SimplifyPortAgainstModel Require Import SimplifyCodesSpec
  SimplifyCodesDecl SimplifyStatesSpec SimplifyStatesProofs
  SimplifyReachedSpec SimplifyReachedProofs SimplifyTextCallsSpec.
Import ListNotations.

Theorem let_cont_up_run : let_cont_up_run_statement.
Proof.
  intros starts Rs Xs Ss Wks Us Ws Is good covered answers_of answers_ok
    asks_up acc_ok St HX Hel Htext f IH w se uacc ar n s out s' k_m hp hmd
    hterm body_m Hok Hheld Eterm Hdata Hclause Hacc Hans Hansok Hnames H.
  pose proof (reached_stays_laws list_of_record (simplify_start starts)
                (simplify_seed starts)) as L.
  rewrite Eterm in Hansok.
  destruct Hdata
    as (rest & t & r & c & atl & cont & params0 & sh & is_cold0 & epa0
        & iepa0 & rids & oip & iep & se_b & target & Hse & Hseb & Hk & Db
        & Dh).
  destruct Hclause as [Hclosed Hnest].
  (* THE CALLS OF THE WAY UP. *)
  destruct (rebuild_let_cont_calls (Xs s) f se uacc ar n s out s' rest t r c
              atl cont params0 sh is_cold0 epa0 iepa0 rids oip iep se_b
              (HX s) Hel Htext Hse Hseb H)
    as (g & no1 & cm1 & ue1 & params & epa & v & uacc2 & cb1 & Ef & Hst1
        & Hrun1 & Hcb1).
  subst f.
  destruct (Hnest rest t r c atl cont params0 sh is_cold0 epa0 iepa0 rids
              oip iep se_b target (uw_after w) (uw_names w) n no1 cm1 ue1
              params epa v uacc2 Hse Hseb Hk Db Dh Hans Hansok Hacc Hnames
              Hst1)
    as (Vok & Vst & Vheld & Vcov & Vdata & VA & Vacc & Vans & Vansok
        & Vnames & N2).
  (* THE HYPOTHESIS OF THE INDUCTION AT THE HANDLER. *)
  pose proof (IH g (Below_more g (More g) (Below_one g))) as IHu_h.
  destruct (IHu_h
              (inside_world target
                 (answers_inside k_m (Handler hp hmd hterm) (uw_after w))
                 hterm)
              sh uacc2 cb1 n v out s' Vok
              (conj Vheld (conj Vcov (conj Vdata (conj VA (conj Vacc
                 (conj Vans (conj Vansok Vnames)))))))
              Hrun1)
    as (v' & re_h & uacc_h & Hok' & Hst' & Hpost_h & Hrun_cb1).
  (* THE CALLBACK OF THE HANDLER'S REBUILDING. *)
  destruct (Hcb1 re_h uacc_h n v' out s' Hrun_cb1)
    as (w2 & uacc_b2 & cb2 & Hst2 & Hrun2 & Hcb2).
  destruct (N2 v' re_h uacc_h n w2 uacc_b2 Hok' Hst' Hpost_h Hst2)
    as (Wok & Wst & Wheld & Wcov & Wdata & WA & Wacc & Wans & Wansok
        & Wnames & N4).
  (* THE HYPOTHESIS OF THE INDUCTION AT THE BODY. *)
  pose proof (IH (More g) (Below_one (More g))) as IHu_b.
  destruct (IHu_b
              (inside_world (uw_tenv w)
                 (answers_inside k_m (Handler hp hmd hterm) (uw_after w))
                 body_m)
              se_b uacc_b2 cb2 n w2 out s' Wok
              (conj Wheld (conj Wcov (conj Wdata (conj WA (conj Wacc
                 (conj Wans (conj Wansok Wnames)))))))
              Hrun2)
    as (x0 & re_b & uacc_e0 & Xok & Xst & Hpost_b & Hrun_cb2).
  (* THE CALLBACK OF THE BODY'S REBUILDING. *)
  destruct (N4 x0 re_b uacc_e0 n Xok Xst Hpost_b) as [Hzero Hend].
  destruct (Hcb2 re_b uacc_e0 n x0 out s' Hzero Hrun_cb2)
    as (x & uacc_e & Hst3 & Hrun3).
  destruct (Hend x uacc_e Hst3)
    as (Eok & Est & Eheld & Eue & Ecd & Efl & Eacc & Eread).
  destruct Hpost_b as (_ & _ & _ & _ & e' & Hre & Hru & _ & Hnm).
  destruct (Eread e' Hre Hnm) as [Hre' Hnm'].
  (* THE CALL OF THE [after_rebuild] GIVEN. *)
  exists x, re_b, uacc_e.
  split; [exact Eok | ].
  split.
  { apply (stays_trans St L _ _ _ Vst).
    apply (stays_trans St L _ _ _ Hst').
    apply (stays_trans St L _ _ _ Wst).
    exact (stays_trans St L _ _ _ Xst Est). }
  split; [ | exact Hrun3].
  split; [exact Eheld | split; [exact Eue | ]].
  split; [exact Ecd | split; [exact Efl | ]].
  exists e'.
  split; [exact Hre' | split; [ | split; [exact Eacc | exact Hnm']]].
  rewrite Eterm.
  exact
    (let_cont_through_rebuilt good (uw_tenv w) (uw_after w) k_m hp hmd hterm
       body_m e' Hclosed Hru).
Qed.

Theorem let_cont_both_up : let_cont_both_up_statement.
Proof.
  intros starts Rs Xs Ss Wks Us Ws Is good covered uses_of kept reads asks
    answers_of answers_ok asks_up acc_ok St HX Hel Htext Hgives Hwork Hau.
  intros f IH w se uacc ar n s out s' Hok Hpre H.
  destruct Hpre
    as (Hheld & [Hcov Hislc] & Hdata & Hasks & Hacc & Hans & Hansok & Hnames).
  destruct Hislc as (k_m & h_m & body_m & Eterm).
  destruct h_m as [hp hmd hterm].
  rewrite Eterm in Hdata, Hasks.
  cbn [term_data] in Hdata.
  destruct (Hau s uacc (uw_tenv w) se k_m (Handler hp hmd hterm) body_m
              Hasks)
    as [Hci Hck].
  destruct (Hwork _ _ _ _ _ _ _ _ Hdata) as [Hdi | Hdk].
  - exact
      (let_cont_up_run starts Rs Xs Ss Wks Us Ws Is good covered answers_of
         answers_ok asks_up acc_ok HX Hel Htext f IH w se uacc ar n s out s'
         k_m hp hmd hterm body_m Hok Hheld Eterm Hdi Hci Hacc Hans Hansok
         Hnames H).
  - exact
      (let_cont_kept_up_run starts Rs Xs Ss Wks Us Ws Is good covered
         answers_of answers_ok asks_up acc_ok HX Hel Htext Hgives f IH w se
         uacc ar n s out s' k_m hp hmd hterm body_m Hok Hheld Eterm Hdk Hck
         Hacc Hans Hansok Hnames H).
Qed.
