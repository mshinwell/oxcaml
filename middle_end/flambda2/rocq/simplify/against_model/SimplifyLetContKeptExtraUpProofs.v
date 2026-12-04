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

(* THE PROOFS OF THE TWO STATEMENTS OF SimplifyLetContKeptExtraUpSpec.v
   ([let_cont_kept_extra_up_run], [let_cont_extra_both_up]).

   THE PROOF OF THE RUN IS THE TEXT OF THE PROOF OF
   [let_cont_kept_up_run] (SimplifyLetContKeptUpProofs.v), by its
   bytes but where the two forms differ: the data have no part on
   the exits; the premise gives that the answers avoid the
   continuation and no more; at the rebuilding of the body the
   clause gives the two masks, the places, the extra parameters,
   what may be passed and the environment, with what it asks of
   them; the answers of the body; the things of the [Let_cont] made;
   and the model's rule [let_cont_masked_rebuilt] in the place of
   [let_cont_kept_rebuilt]. The second proof: the data are of one
   form or the other; the run of the inlined form
   ([let_cont_up_run], SimplifyLetContBothUpProofs.v), or the run
   above.

   This file follows no file of the compiler. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaValueSpec FlambdaSemanticsSpec FlambdaExitWorldSpec
  FlambdaBindersSpec FlambdaUnusedParamsSpec.
From OxCamlFlambda2Types Require Import FlambdaTypingEnv.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.Simplify_expr.
From SimplifyPort.decl Require Continuation Downwards_acc Flambda
  Simplified_expr Upwards_acc.
From SimplifyPortAgainstModel Require Import FlambdaModelExitsSpec
  FlambdaModelExitsProofs FlambdaModelLetContExtraSpec
  FlambdaModelLetContExtraMaskedSpec FlambdaModelLetContExtraMaskedProofs.
From SimplifyPortAgainstModel Require Import SimplifyExprInductionSpec
  SimplifyLetContRebuildCallsSpec SimplifyLetContKeptRebuildCallsSpec
  SimplifyLetContKeptRebuildCallsProofs SimplifyLetContUpClausesSpec
  SimplifyLetContKeptUpClausesSpec SimplifyLetContKeptUpSpec
  SimplifyLetContBothUpSpec SimplifyLetContBothUpProofs
  SimplifyLetContKeptExtraUpClausesSpec SimplifyLetContKeptExtraUpSpec.
From SimplifyPortAgainstModel Require Import SimplifyCodesSpec
  SimplifyCodesDecl SimplifyStatesSpec SimplifyStatesProofs
  SimplifyReachedSpec SimplifyReachedProofs SimplifyTextCallsSpec.
Import ListNotations.

Theorem let_cont_kept_extra_up_run : let_cont_kept_extra_up_run_statement.
Proof.
  intros starts Rs Xs Ss Wks Us Ws Is good covered answers_of answers_ok
    asks_up acc_ok St HX Hel Htext Hgives f IH w se uacc ar n s out s' k_m hp
    hmd hterm body_m Hok Hheld Eterm Hdata Hclause Hacc Hans Hansok Hnames H.
  pose proof (reached_stays_laws list_of_record (simplify_start starts)
                (simplify_seed starts)) as L.
  destruct Hdata
    as (rest & t & r & c & atl & cont & params0 & sh & is_cold0 & epa0
        & iepa0 & rids & oip & iep & se_b & target & Hse & Hseb & Hk & Db
        & Dh).
  destruct Hclause as [Hclosed Hnest].
  rewrite Eterm in Hansok.
  pose proof (Hgives k_m (Handler hp hmd hterm) body_m (uw_after w) Hansok)
    as Havoid.
  (* THE CALLS OF THE WAY UP. *)
  destruct (rebuild_let_cont_kept_calls (Xs s) f se uacc ar n s out s' rest t
              r c atl cont params0 sh is_cold0 epa0 iepa0 rids oip iep se_b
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
    as (mask & places & extra_mask & extra & passes & target_up & Wok & Wst
        & Wheld & Wcov & Wdata & WA & Wacc & Wans & Wansok & Wnames & Wadm
        & Wstable & Wplaces & Wnew & N4).
  (* THE HYPOTHESIS OF THE INDUCTION AT THE BODY. *)
  pose proof (IH (More g) (Below_one (More g))) as IHu_b.
  destruct (IHu_b
              (inside_world (uw_tenv w)
                 (answers_masked_inside k_m (Handler hp hmd hterm) mask places
                    extra_mask passes (uw_after w))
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
    as (md' & handler' & Hre' & Hfits & Hfits2 & Hacc' & Hruh' & Hcc'
        & Hnm').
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
    (Let_cont_non_recursive k_m
       (Handler
          (at_places places (keep_all_or mask hp)
             (keep_all_or extra_mask extra))
          md' handler')
       e_b').
  split; [exact Hre' | split; [ | split; [exact Eacc | exact Hnm']]].
  rewrite Eterm.
  exact
    (let_cont_masked_rebuilt good good (uw_tenv w) target_up (uw_after w) k_m
       hp hmd md' mask places extra extra_mask passes hterm handler' body_m
       e_b' Hclosed Hcc' Havoid Wstable Hfits Hfits2 Wplaces Wnew Hacc' Wadm
       Hrub Hruh').
Qed.

Theorem let_cont_extra_both_up : let_cont_extra_both_up_statement.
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
      (let_cont_kept_extra_up_run starts Rs Xs Ss Wks Us Ws Is good covered
         answers_of answers_ok asks_up acc_ok HX Hel Htext Hgives f IH w se
         uacc ar n s out s' k_m hp hmd hterm body_m Hok Hheld Eterm Hdk Hck
         Hacc Hans Hansok Hnames H).
Qed.
