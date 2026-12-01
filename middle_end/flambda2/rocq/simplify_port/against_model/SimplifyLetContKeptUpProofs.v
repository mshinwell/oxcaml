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

(* THE PROOFS OF THE TWO STATEMENTS OF SimplifyLetContKeptUpSpec.v
   ([let_cont_kept_up_run], [let_cont_kept_up]): the way up of a
   [Let_cont] that is not recursive and is kept.

   THE ORDER OF THE FIRST PROOF: the data of the [Let_cont]; the
   calls of the way up ([rebuild_let_cont_kept_calls]); the
   hypothesis of the induction at the handler, two units of fuel
   below; the callback of the handler's rebuilding, where the clause
   gives that the handler stays; the hypothesis at an expression that
   reads as the rest, one unit below; the callback of the body's
   rebuilding, where the clause gives that the [Let_cont] is made;
   then [up_post] of what the [after_rebuild] is called on, from the
   clause of [asks_up] and the model's rule of a [Let_cont] that
   stays ([let_cont_kept_rebuilt]). The second proof reads the data
   of the term and applies the first.

   This file follows no file of the compiler. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaValueSpec FlambdaSemanticsSpec FlambdaBindersSpec
  FlambdaUnusedParamsSpec.
From OxCamlFlambda2Types Require Import FlambdaTypingEnv.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.Simplify_expr.
From SimplifyPort.decl Require Continuation Downwards_acc Flambda
  Simplified_expr Upwards_acc.
From SimplifyPortAgainstModel Require Import FlambdaModelExitsSpec
  FlambdaModelExitsProofs.
From SimplifyPortAgainstModel Require Import SimplifyExprInductionSpec
  SimplifyLetContRebuildCallsSpec SimplifyLetContKeptRebuildCallsSpec
  SimplifyLetContKeptRebuildCallsProofs SimplifyLetContUpClausesSpec
  SimplifyLetContKeptUpClausesSpec SimplifyLetContKeptUpSpec.
From SimplifyPortAgainstModel Require Import SimplifyCodesSpec
  SimplifyCodesDecl SimplifyStatesSpec SimplifyStatesProofs
  SimplifyReachedSpec SimplifyReachedProofs SimplifyTextCallsSpec.
Import ListNotations.

Theorem let_cont_kept_up_run : let_cont_kept_up_run_statement.
Proof.
  intros starts Rs Xs Ss Wks Us Ws Is good covered answers_of answers_ok
    asks_up acc_ok St HX Hel Htext Hgives f IH w se uacc ar n s out s' k_m hp
    hmd hterm body_m Hok Hheld Eterm Hdata Hclause Hacc Hans Hansok Hnames H.
  pose proof (reached_stays_laws list_of_record (simplify_start starts)
                (simplify_seed starts)) as L.
  destruct Hdata
    as (rest & t & r & c & atl & cont & params0 & sh & is_cold0 & epa0
        & iepa0 & rids & oip & iep & se_b & target & Hse & Hseb & Hk & Db
        & Dh & Hadm).
  destruct Hclause as [Hclosed Hnest].
  rewrite Eterm in Hansok.
  destruct (Hgives k_m (Handler hp hmd hterm) body_m (uw_after w) Hansok)
    as [Havoid Hstable].
  (* THE CALLS OF THE WAY UP. *)
  destruct (rebuild_let_cont_kept_calls (Xs s) f se uacc ar n s out s' rest t
              r c atl cont params0 sh is_cold0 epa0 iepa0 rids oip iep se_b
              (HX s) Hel Htext Hse Hseb H)
    as (g & no1 & cm1 & ue1 & params & epa & v & uacc2 & cb1 & Ef & Hst1
        & Hrun1 & Hcb1).
  subst f.
  destruct (Hnest rest t r c atl cont params0 sh is_cold0 epa0 iepa0 rids
              oip iep se_b target (uw_after w) (uw_names w) n no1 cm1 ue1
              params epa v uacc2 Hse Hseb Hk Db Dh Hadm Hans Hansok Hacc
              Hnames Hst1)
    as (Vok & Vst & Vheld & Vcov & Vdata & VA & Vacc & Vans & Vansok
        & Vnames & N2).
  (* THE HYPOTHESIS OF THE INDUCTION AT THE HANDLER. *)
  pose proof (IH g (Below_more g (More g) (Below_one g))) as IHu_h.
  destruct (IHu_h (inside_world target (uw_after w) hterm) sh uacc2 cb1 n v
              out s' Vok
              (conj Vheld (conj Vcov (conj Vdata (conj VA (conj Vacc
                 (conj Vans (conj Vansok Vnames)))))))
              Hrun1)
    as (v' & re_h & uacc_h & Hok' & Hst' & Hpost_h & Hrun_cb1).
  (* THE CALLBACK OF THE HANDLER'S REBUILDING. *)
  destruct (Hcb1 re_h uacc_h n v' out s' Hrun_cb1)
    as (rw & used & handler3 & is_cold & cost & ch & fn2 & uacc5 & uenv
        & w20 & Hps & Hcont).
  destruct (N2 v' re_h uacc_h n rw used handler3 is_cold cost ch fn2 uacc5
              uenv w20 Hok' Hst' Hpost_h Hps)
    as [Hstays N3].
  destruct (Hcont Hstays) as (w2 & uacc_b2 & cb2 & Hes & Hrun2 & Hcb2).
  destruct (N3 w2 uacc_b2 Hes)
    as (mask & Wok & Wst & Wheld & Wcov & Wdata & WA & Wacc & Wans & Wansok
        & Wnames & N4).
  (* THE HYPOTHESIS OF THE INDUCTION AT THE BODY. *)
  pose proof (IH (More g) (Below_one (More g))) as IHu_b.
  destruct (IHu_b
              (inside_world (uw_tenv w)
                 (answers_kept_inside k_m (Handler hp hmd hterm) mask
                    (uw_after w))
                 body_m)
              se_b uacc_b2 cb2 n w2 out s' Wok
              (conj Wheld (conj Wcov (conj Wdata (conj WA (conj Wacc
                 (conj Wans (conj Wansok Wnames)))))))
              Hrun2)
    as (x0 & re_b & uacc_e0 & Xok & Xst & Hpost_b & Hrun_cb2).
  (* THE CALLBACK OF THE BODY'S REBUILDING. *)
  destruct (N4 x0 re_b uacc_e0 n Xok Xst Hpost_b) as [Hmade Hend].
  destruct (Hcb2 re_b uacc_e0 n x0 out s' Hmade Hrun_cb2)
    as (x & re_e & uacc_e & Hst3 & Hrun3).
  destruct (Hend x re_e uacc_e Hst3)
    as (Eok & Est & Eheld & Eue & Ecd & Efl & Eacc & Eread).
  destruct Hpost_h as (_ & _ & _ & _ & e_h' & Hreh & Hruh & _ & Hnmh).
  destruct Hpost_b as (_ & _ & _ & _ & e_b' & Hreb & Hrub & _ & Hnmb).
  destruct (Eread e_h' e_b' Hreh Hruh Hnmh Hreb Hnmb)
    as (md' & handler' & Hre' & Hfits & Hmk & Hruh' & Hcc' & Hnm').
  (* THE CALL OF THE [after_rebuild] GIVEN. *)
  exists x, re_e, uacc_e.
  split; [exact Eok | ].
  split.
  { apply (stays_trans St L _ _ _ Vst).
    apply (stays_trans St L _ _ _ Hst').
    apply (stays_trans St L _ _ _ Wst).
    exact (stays_trans St L _ _ _ Xst Est). }
  split; [ | exact Hrun3].
  split; [exact Eheld | split; [exact Eue | ]].
  split; [exact Ecd | split; [exact Efl | ]].
  exists
    (Let_cont_non_recursive k_m (Handler (keep_all_or mask hp) md' handler')
       e_b').
  split; [exact Hre' | split; [ | split; [exact Eacc | exact Hnm']]].
  rewrite Eterm.
  exact
    (let_cont_kept_rebuilt good good (uw_tenv w) target (uw_after w) k_m hp
       hmd md' mask hterm handler' body_m e_b' Hclosed Hcc' Havoid Hstable
       Hfits Hmk Hadm Hrub Hruh').
Qed.

Theorem let_cont_kept_up : let_cont_kept_up_statement.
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
  apply Hwork in Hdata.
  exact
    (let_cont_kept_up_run starts Rs Xs Ss Wks Us Ws Is good covered
       answers_of answers_ok asks_up acc_ok HX Hel Htext Hgives f IH w se
       uacc ar n s out s' k_m hp hmd hterm body_m Hok Hheld Eterm Hdata
       (Hau s uacc (uw_tenv w) se k_m (Handler hp hmd hterm) body_m Hasks)
       Hacc Hans Hansok Hnames H).
Qed.
