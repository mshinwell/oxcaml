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

(* THE PROOFS OF THE TWO STATEMENTS OF
   SimplifyLetContKeptExtraUpClausesSpec.v. 1. The data of the kept
   form give the data with extra parameters: the same parts, without
   the last. 2. The monotony of the clause, down the nest as the
   proof of the monotony of the kept clause goes
   (SimplifyLetContKeptUpClausesProofs.v).

   This file follows no file of the compiler. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaValueSpec FlambdaSemanticsSpec FlambdaExitWorldSpec
  FlambdaBindersSpec.
From OxCamlFlambda2Types Require Import FlambdaTypingEnv.
From SimplifyPort Require Import Port_monad Kit_laws.
From SimplifyPortAgainstModel Require Import FlambdaModelExitsSpec
  FlambdaModelLetContExtraSpec FlambdaModelLetContExtraMaskedSpec.
From SimplifyPortAgainstModel Require Import SimplifyExprInductionSpec
  SimplifyLetContRebuildCallsSpec SimplifyLetContKeptRebuildCallsSpec
  SimplifyLetContUpClausesSpec SimplifyLetContKeptUpClausesSpec
  SimplifyLetContKeptExtraUpClausesSpec.
From SimplifyPortAgainstModel Require Import SimplifyStatesSpec
  SimplifyCodesDecl SimplifyReachedSpec SimplifyTextCallsSpec.
Import ListNotations.

(* ======================================================================== *)
(* 1. The data of the kept form give the data with extra parameters         *)
(* ======================================================================== *)

Theorem let_cont_kept_data_gives_extra : let_cont_kept_data_gives_extra_statement.
Proof.
  intros X good D_h D_b tenv k h body se
    (rest & t & r & c & atl & cont & params0 & sh & is_cold0 & epa0 & iepa0
     & rids & oip & iep & se_b & target & Hse & Hseb & Hk & Db & Dh & _).
  exists rest, t, r, c, atl, cont, params0, sh, is_cold0, epa0, iepa0, rids,
    oip, iep, se_b, target.
  exact (conj Hse (conj Hseb (conj Hk (conj Db Dh)))).
Qed.

(* ======================================================================== *)
(* 2. The clause is monotone                                                *)
(* ======================================================================== *)

Theorem let_cont_kept_extra_asks_up_monotone : let_cont_kept_extra_asks_up_monotone_statement.
Proof.
  intros St Rs Xs Ss Wks Us good covered answers_of answers_ok acc_ok A A' HA
    s uacc tenv se k_m h_m body_m [Hc Hn].
  split; [exact Hc | ].
  intros rest t r c atl cont params0 sh is_cold0 epa0 iepa0 rids oip iep se_b
    target after names n no1 cm1 ue1 params epa v uacc2 Hse Hseb Hk Db Dh
    Hans Hok Hacc Hnm Hst.
  destruct (Hn rest t r c atl cont params0 sh is_cold0 epa0 iepa0 rids oip
              iep se_b target after names n no1 cm1 ue1 params epa v uacc2
              Hse Hseb Hk Db Dh Hans Hok Hacc Hnm Hst)
    as (a1 & a2 & a3 & a4 & a5 & aA & a7 & a8 & a9 & a10 & N).
  refine
    (conj a1 (conj a2 (conj a3 (conj a4 (conj a5
       (conj (HA _ _ _ _ _ aA) (conj a7 (conj a8 (conj a9 (conj a10 _)))))))))).
  intros v' re_h uacc_h m rw used handler3 is_cold cost ch fn2 uacc5 uenv w20
    Hok' Hst' Hpost Hps.
  destruct (N v' re_h uacc_h m rw used handler3 is_cold cost ch fn2 uacc5
              uenv w20 Hok' Hst' Hpost Hps)
    as [Hstays N2].
  split; [exact Hstays | ].
  intros w uacc_b2 Hes.
  destruct (N2 w uacc_b2 Hes)
    as (mask & places & extra_mask & extra & passes & target_up & b1 & b2
        & b3 & b4 & b5 & bA & b7 & b8 & b9 & b10 & N').
  exists mask, places, extra_mask, extra, passes, target_up.
  exact
    (conj b1 (conj b2 (conj b3 (conj b4 (conj b5
       (conj (HA _ _ _ _ _ bA)
          (conj b7 (conj b8 (conj b9 (conj b10 N')))))))))).
Qed.
