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
   SimplifyLetContKeptOrExtraUpClausesSpec.v.
   [let_cont_two_clauses_give]: by the form of the data. Of the kept
   form, the left side of the clause. Of the inlined form, the
   right side: the parts of the simplified expression are one
   reading, they have the mark "a single inlinable use", and the
   nest of the clause with extra parameters is of parts without it
   ([mark_differs]: the eliminator of the handlers, on what the
   maker made, hands the groups, and the two groups differ in the
   mark).
   [let_cont_kept_or_extra_asks_up_monotone]: by
   [let_cont_kept_asks_up_monotone]
   (SimplifyLetContKeptUpClausesProofs.v) and
   [let_cont_kept_extra_asks_up_monotone]
   (SimplifyLetContKeptExtraUpClausesProofs.v).

   This file follows no file of the compiler. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaValueSpec FlambdaSemanticsSpec FlambdaBindersSpec.
From OxCamlFlambda2Types Require Import FlambdaTypingEnv.
From SimplifyPort Require Import Port_monad Kit_laws.
From SimplifyPort.decl Require Removed_operations Simplified_expr.
From SimplifyPortAgainstModel Require Import FlambdaModelExitsSpec.
From SimplifyPortAgainstModel Require Import SimplifyExprInductionSpec
  SimplifyLetContRebuildCallsSpec SimplifyLetContKeptRebuildCallsSpec
  SimplifyLetContUpClausesSpec SimplifyLetContKeptUpClausesSpec
  SimplifyLetContKeptUpClausesProofs SimplifyLetContKeptExtraUpClausesSpec
  SimplifyLetContKeptExtraUpClausesProofs
  SimplifyLetContKeptOrExtraUpClausesSpec.
From SimplifyPortAgainstModel Require Import SimplifyStatesSpec
  SimplifyCodesDecl SimplifyReachedSpec SimplifyTextCallsSpec.
Import ListNotations.

(* ======================================================================== *)
(* 1. What the two clauses asked together give                              *)
(* ======================================================================== *)

(* Parts with the mark are not parts without it: the eliminator of
   the handlers, on what the maker made, hands the groups. *)
Lemma mark_differs :
  let_cont_eliminators ->
  ocaml_state ->
  forall atl atl' cont cont' h h' oip oip' iep iep' rest rest'
    (t t' : SEu.simplified_terminator_)
    (r r' : SimplifyPort.decl.Removed_operations.t) (c c' : bool),
    (SEu.Simplified_let_cont
       (SEu.mk_simplified_let_cont_handlers atl
          [SEu.Non_recursive cont h true] oip iep)
       rest,
     t, r, c)
    = (SEu.Simplified_let_cont
         (SEu.mk_simplified_let_cont_handlers atl'
            [SEu.Non_recursive cont' h' false] oip' iep')
         rest',
       t', r', c') ->
    False.
Proof.
  intros Hel s atl atl' cont cont' h h' oip oip' iep iep' rest rest' t t' r
    r' c c' E.
  assert
    (Em :
       SEu.mk_simplified_let_cont_handlers atl
         [SEu.Non_recursive cont h true] oip iep
       = SEu.mk_simplified_let_cont_handlers atl'
           [SEu.Non_recursive cont' h' false] oip' iep')
    by congruence.
  pose proof
    (proj1 Hel _ atl [SEu.Non_recursive cont h true] oip iep
       (fun _ g _ _ => ret g) 0 s)
    as E1.
  rewrite Em in E1.
  rewrite
    (proj1 Hel _ atl' [SEu.Non_recursive cont' h' false] oip' iep'
       (fun _ g _ _ => ret g) 0 s)
    in E1.
  rewrite !run_ret in E1.
  discriminate E1.
Qed.

Theorem let_cont_two_clauses_give : let_cont_two_clauses_give_statement.
Proof.
  intros St Rs Xs Ss Wks Us good covered answers_of answers_ok acc_ok A s
    uacc tenv se k_m h_m body_m Hel Hwork Hdata [Hci Hck].
  split; [exact Hci | ].
  destruct h_m as [hp hmd hterm].
  cbn [term_data] in Hdata.
  destruct (Hwork _ _ _ _ _ _ _ Hdata) as [Hdi | Hdk].
  - (* The inlined form: the parts have the mark, and the nest of the
       clause with extra parameters is of parts without it. *)
    right.
    destruct Hck as [Hc _].
    split; [exact Hc | ].
    intros rest t r c atl cont params0 sh is_cold0 epa0 iepa0 rids oip iep
      se_b target after names n no1 cm1 ue1 params epa v uacc2 Hse.
    exfalso.
    destruct Hdi
      as (rest' & t' & r' & c' & atl' & cont' & params0' & sh' & is_cold0'
          & epa0' & iepa0' & rids' & oip' & iep' & se_b' & target' & Hse'
          & _).
    rewrite Hse' in Hse.
    unfold one_inlinable_handler, one_kept_handler in Hse.
    exact
      (mark_differs Hel s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hse).
  - (* The kept form: the left side. *)
    left.
    exact (conj Hdk Hck).
Qed.

(* ======================================================================== *)
(* 2. The clause is monotone                                                *)
(* ======================================================================== *)

Theorem let_cont_kept_or_extra_asks_up_monotone : let_cont_kept_or_extra_asks_up_monotone_statement.
Proof.
  intros St Rs Xs Ss Wks Us good covered answers_of answers_ok acc_ok A A' HA
    s uacc tenv se k_m h_m body_m [[Hd Hk] | Hx].
  - left.
    split; [exact Hd | ].
    exact
      (let_cont_kept_asks_up_monotone St Rs Xs Ss Wks Us good covered
         answers_of answers_ok acc_ok A A' HA s uacc tenv se k_m h_m body_m
         Hk).
  - right.
    exact
      (let_cont_kept_extra_asks_up_monotone St Rs Xs Ss Wks Us good covered
         answers_of answers_ok acc_ok A A' HA s uacc tenv se k_m h_m body_m
         Hx).
Qed.
