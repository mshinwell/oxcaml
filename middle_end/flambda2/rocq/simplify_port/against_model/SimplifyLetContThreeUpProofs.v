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

(* THE PROOF OF THE STATEMENT OF SimplifyLetContThreeUpSpec.v
   ([let_cont_three_up]): the data of the term are of one of the
   three forms. Of the inlined form: [let_cont_up_run]
   (SimplifyLetContBothUpProofs.v). Of the two others, by the side
   of the clause that holds: the left side, [let_cont_kept_up_run]
   (SimplifyLetContKeptUpProofs.v) with the data of the kept form
   that the clause carries; the right side,
   [let_cont_kept_extra_up_run] (SimplifyLetContKeptExtraUpProofs.v)
   with the data with extra parameters, which the data of the kept
   form give ([let_cont_kept_data_gives_extra]).

   This file follows no file of the compiler. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaValueSpec FlambdaSemanticsSpec FlambdaBindersSpec.
From OxCamlFlambda2Types Require Import FlambdaTypingEnv.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.Simplify_expr.
From SimplifyPort.decl Require Continuation Downwards_acc Flambda
  Simplified_expr Upwards_acc.
From SimplifyPortAgainstModel Require Import FlambdaModelExitsSpec.
From SimplifyPortAgainstModel Require Import SimplifyExprInductionSpec
  SimplifyLetContRebuildCallsSpec SimplifyLetContKeptRebuildCallsSpec
  SimplifyLetContUpClausesSpec SimplifyLetContKeptUpClausesSpec
  SimplifyLetContKeptUpSpec SimplifyLetContKeptUpProofs
  SimplifyLetContBothUpSpec SimplifyLetContBothUpProofs
  SimplifyLetContKeptExtraUpClausesSpec
  SimplifyLetContKeptExtraUpClausesProofs SimplifyLetContKeptExtraUpSpec
  SimplifyLetContKeptExtraUpProofs SimplifyLetContKeptOrExtraUpClausesSpec
  SimplifyLetContThreeUpSpec.
From SimplifyPortAgainstModel Require Import SimplifyCodesSpec
  SimplifyCodesDecl SimplifyStatesSpec SimplifyReachedSpec
  SimplifyTextCallsSpec.
Import ListNotations.

Theorem let_cont_three_up : let_cont_three_up_statement.
Proof.
  intros starts Rs Xs Ss Wks Us Ws Is good covered uses_of kept reads asks
    answers_of answers_ok asks_up acc_ok St HX Hel Htext Hgives Hwork Hau.
  assert (Havoid : answers_ok_gives_avoid answers_ok).
  { intros k h body after Hansok.
    exact (proj1 (Hgives k h body after Hansok)). }
  intros f IH w se uacc ar n s out s' Hok Hpre H.
  destruct Hpre
    as (Hheld & [Hcov Hislc] & Hdata & Hasks & Hacc & Hans & Hansok & Hnames).
  destruct Hislc as (k_m & h_m & body_m & Eterm).
  destruct h_m as [hp hmd hterm].
  rewrite Eterm in Hdata, Hasks.
  cbn [term_data] in Hdata.
  destruct (Hau s uacc (uw_tenv w) se k_m (Handler hp hmd hterm) body_m
              Hasks)
    as [Hci Hcke].
  destruct (Hwork _ _ _ _ _ _ _ _ Hdata) as [Hdi | [Hdk | Hdx]].
  - (* The inlined form. *)
    exact
      (let_cont_up_run starts Rs Xs Ss Wks Us Ws Is good covered answers_of
         answers_ok asks_up acc_ok HX Hel Htext f IH w se uacc ar n s out s'
         k_m hp hmd hterm body_m Hok Hheld Eterm Hdi Hci Hacc Hans Hansok
         Hnames H).
  - (* The kept form. *)
    destruct Hcke as [[Hkd Hck] | Hcx].
    + cbn [handler_term] in Hkd.
      exact
        (let_cont_kept_up_run starts Rs Xs Ss Wks Us Ws Is good covered
           answers_of answers_ok asks_up acc_ok HX Hel Htext Hgives f IH w se
           uacc ar n s out s' k_m hp hmd hterm body_m Hok Hheld Eterm Hkd Hck
           Hacc Hans Hansok Hnames H).
    + exact
        (let_cont_kept_extra_up_run starts Rs Xs Ss Wks Us Ws Is good covered
           answers_of answers_ok asks_up acc_ok HX Hel Htext Havoid f IH w se
           uacc ar n s out s' k_m hp hmd hterm body_m Hok Hheld Eterm
           (let_cont_kept_data_gives_extra (Xs s) good _ _ _ _ _ _ _ Hdk) Hcx
           Hacc Hans Hansok Hnames H).
  - (* The data with extra parameters. *)
    destruct Hcke as [[Hkd Hck] | Hcx].
    + cbn [handler_term] in Hkd.
      exact
        (let_cont_kept_up_run starts Rs Xs Ss Wks Us Ws Is good covered
           answers_of answers_ok asks_up acc_ok HX Hel Htext Hgives f IH w se
           uacc ar n s out s' k_m hp hmd hterm body_m Hok Hheld Eterm Hkd Hck
           Hacc Hans Hansok Hnames H).
    + exact
        (let_cont_kept_extra_up_run starts Rs Xs Ss Wks Us Ws Is good covered
           answers_of answers_ok asks_up acc_ok HX Hel Htext Havoid f IH w se
           uacc ar n s out s' k_m hp hmd hterm body_m Hok Hheld Eterm Hdx Hcx
           Hacc Hans Hansok Hnames H).
Qed.
