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

(* THE PROOF OF THE STATEMENT OF
   SimplifyLetContRecursiveRebuildCallsSpec.v
   ([rebuild_let_cont_recursive_calls]): the text of [rebuild_expr],
   of [rebuild_let_cont], [prepare_to_rebuild_handlers],
   [rebuild_continuation_handlers_loop] (the arm of a recursive group
   and its local loop), [rebuild_single_recursive_handler],
   [prepare_to_rebuild_body] and [rebuild_let_cont_], taken apart call
   by call at the fuel of each run.

   NO FACT OF THE STATES IS USED OR PROVED: each computation is taken
   by the tactic [rsub] of SimplifyLetContToBodyTraceProofs.v, which
   says of a sub-expression that it returned, at the fuel, from the
   state where the one before ended; a value returned is taken by
   the lemmas [run_ret_bind] and [run_ret_inv] of that file, a
   grouping of computations by its [run_bind_assoc], the fuel that
   the text reads by its [run_get_fuel_bind]. FIVE BRANCHES ARE
   CLOSED BY WHAT DOES NOT RETURN: a run out of fuel, three times
   ([rec_up_out_of_fuel], below), and a fatal error of the text,
   twice (the rewrite of the continuation is not found; the
   invariant parameters differ: [fatal_errorf_args_never_returns],
   Kit_laws.v). NO TACTIC IS DEFINED HERE.

   HOW THE STEPS WERE FOUND. The steps were found by an exploration
   (a file with tactics of its own that took the computations one by
   one and printed each step); a script wrote those steps out as the
   lines below. The exploration is not a file of this unit, and
   nothing here depends on it: what is checked is this file.

   THE LOOP AND ITS CONTINUATION are the local function of the text
   and the function that the text gives it; the proof gives them to
   the statement as they stand in the hypothesis (no line writes
   them out), and one turn is one unfolding of the loop at a fuel
   [More g'].

   This file follows no file of the compiler: it steps through the
   Rocq text of Simplify by the names of that text, and writes out no
   function of it. *)

From Stdlib Require Import ZArith List Bool.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.Simplify_expr SimplifyPort.Simplify_let_cont_expr.
From SimplifyPort.decl Require Apply_cont_rewrite Apply_cont_rewrite_id
  Bound_parameter Bound_parameters Continuation
  Continuation_extra_params_and_args Cost_metrics Name_occurrences
  Num_occurrences Rebuilt_expr Simplified_expr Simplify_common
  Simplify_let_cont_expr Upwards_acc Upwards_env.
From SimplifyPortAgainstModel Require Import SimplifyExprFormsSpec
  SimplifyLetContToBodyTraceSpec SimplifyLetContToBodyTraceProofs
  SimplifyLetContRebuildCallsSpec SimplifyLetContRecursiveRebuildCallsSpec.
Import ListNotations.

(* A computation that is out of fuel does not return. *)
Lemma rec_up_out_of_fuel {A : Type} (n : nat) (s : ocaml_state) (r : A)
    (s' : ocaml_state) :
  run (@out_of_fuel A) n s = Returned r s' -> False.
Proof. intro H. cbv [run out_of_fuel] in H. discriminate H. Qed.

Theorem rebuild_let_cont_recursive_calls : rebuild_let_cont_recursive_calls_statement.
Proof.
  intros X f se uacc ar n s out s' rest t r c atl hsmap oip iep se_b HX
    [Hel1 Hel2] Htext Hmade Hse Hseb H.
  (* Two units of fuel: [rebuild_expr], then its local function. *)
  destruct f as [ | f1].
  { cbn [SimplifyPort.Simplify_expr.rebuild_expr] in H.
    exact (False_ind _ (rec_up_out_of_fuel _ _ _ _ H)). }
  cbn [SimplifyPort.Simplify_expr.rebuild_expr] in H.
  rewrite (match_t_parts X HX) in H. rewrite Hse in H. rnorm H.
  destruct f1 as [ | g].
  { rnorm H. exact (False_ind _ (rec_up_out_of_fuel _ _ _ _ H)). }
  rnorm H.
  unfold papp1 in H.
  rsub in H as tmp1 z1 Z1.
  destruct (run_ret_inv _ _ _ _ _ Z1) as [Et1 Ez1]. subst tmp1 z1.
  rsub in H as tmp2 z2 Z2.
  destruct (run_ret_inv _ _ _ _ _ Z2) as [Et2 Ez2]. subst tmp2 z2.
  (* The declared [rebuild_let_cont] as its text. *)
  apply Htext in H.
  unfold LCu.rebuild_let_cont in H. rewrite run_ret_bind in H. rnorm H.
  unfold LCu.prepare_to_rebuild_handlers in H.
  rsub in H as a z Z. rsub in H as a0 z0 Z0. rsub in H as a1 z1 Z3.
  unfold one_recursive_group in H.
  rewrite Hel1 in H. rnorm H.
  cbn [LCu.rebuild_continuation_handlers_loop] in H.
  rsub in H as a2 z2 Z4.
  rewrite run_get_fuel_bind in H. rnorm H.
  exists g, (fuel_of_nat n), a, a0, a1, a2, z2. do 2 eexists.
  split; [reflexivity | ].
  split.
  { unfold rec_up_prefix_station. do 3 eexists.
    repeat (split; [eassumption | ]). eassumption. }
  split; [exact H | ].
  clear H.
  split.
  { (* A CALL OF THE LOOP. *)
    intros fl uacc_l inv remaining rebuilt k pp x0 r2 t2 H.
    destruct fl as [ | g1].
    { rnorm H. exact (False_ind _ (rec_up_out_of_fuel _ _ _ _ H)). }
    exists g1. split; [reflexivity | ].
    rnorm H. cbv beta iota zeta delta [seq] in H.
    cbn [LCu.handler LCu.handler_expr LCu.name_occurrences_of_handler
      LCu.cost_metrics_of_handler LCu.simplified_body_
      LCu.handlers_from_the_inside_to_the_outside
      LCu.name_occurrences_of_subsequent_exprs
      LCu.cost_metrics_of_subsequent_exprs LCu.uenv_of_subsequent_exprs
      LCu.handlers_from_the_inside_to_the_outside_
      LCu.name_occurrences_of_subsequent_exprs_
      LCu.cost_metrics_of_subsequent_exprs_ LCu.uenv_of_subsequent_exprs_] in
      H.
    rsub in H as a3 z3 Z5.
    destruct a3 as [[cont handler] | ].
    { (* The loop takes a handler. *)
      left. rnorm H. rsub in H as a3 z4 Z6. rsub in H as a4 z5 Z7.
      destruct (run_bind_inv _ _ _ _ _ _ Z7) as (b1 & y1 & Zb1 & Zb2).
      destruct (Hmade handler)
        as (params & sh & ie & ic & epa & iepa & rids & Eh).
      subst handler.
      rewrite Hel2 in H. rnorm H.
      exists cont, params, sh, ie, ic, epa, iepa, rids, a3, z4, a4, z5.
      eexists.
      split.
      { unfold rec_up_pick_station. do 1 eexists.
        split; eassumption. }
      split.
      { unfold rec_up_enter_station. exists b1, y1. split; eassumption. }
      split; [exact H | ].
      (* THE CALLBACK OF THE HANDLER'S REBUILDING. *)
      clear H. intros re_h uacc_h qq y0 r3 t3 H. rnorm H.
      cbv beta iota zeta delta [seq] in H.
      cbn [LCu.handler LCu.handler_expr LCu.name_occurrences_of_handler
        LCu.cost_metrics_of_handler LCu.simplified_body_
        LCu.handlers_from_the_inside_to_the_outside
        LCu.name_occurrences_of_subsequent_exprs
        LCu.cost_metrics_of_subsequent_exprs LCu.uenv_of_subsequent_exprs
        LCu.handlers_from_the_inside_to_the_outside_
        LCu.name_occurrences_of_subsequent_exprs_
        LCu.cost_metrics_of_subsequent_exprs_ LCu.uenv_of_subsequent_exprs_]
        in H.
      rsub in H as a5 z6 Z8. destruct a5 as [p q r0 u]. rnorm H.
      repeat rewrite run_bind_assoc in H. rsub in H as a5 z7 Z9.
      repeat rewrite run_bind_assoc in H. rsub in H as a6 z8 Z10.
      destruct a6 as [rw | ].
      2: { rnorm H.
           destruct (run_bind_inv _ _ _ _ _ _ H) as (af & sf & Xf & _).
           exact
             (False_ind _
                (fatal_errorf_args_never_returns _ _ _ _ _ _ Xf)). }
      rnorm H. rewrite run_ret_bind in H. rnorm H.
      repeat rewrite run_bind_assoc in H. rsub in H as a6 z9 Z11.
      rsub in H as a7 z10 Z12. rsub in H as a8 z11 Z13.
      destruct a8 as [p0 q0]. rnorm H. rsub in H as a8 z12 Z14.
      rsub in H as a9 z13 Z15. destruct a9 as [p1 q1]. rnorm H.
      repeat rewrite run_bind_assoc in H. rsub in H as a9 z14 Z16.
      rsub in H as a10 z15 Z17. repeat rewrite run_bind_assoc in H.
      rsub in H as a11 z16 Z18. rsub in H as a12 z17 Z19.
      destruct inv as [ip0 | ].
      { rnorm H. repeat rewrite run_bind_assoc in H. rsub in H as a13 z18 Z20.
        destruct a13.
        2: { cbn [negb] in H. rnorm H.
             destruct (run_bind_inv _ _ _ _ _ _ H) as (af & sf & Xf & _).
             exact
               (False_ind _
                  (fatal_errorf_args_never_returns _ _ _ _ _ _ Xf)). }
        cbn [negb] in H. rnorm H. rewrite run_ret_bind in H. rnorm H.
        rsub in H as a13 z19 Z21.
        exists rw, p1, q1, a10, p0, a12, u, q0, z17. do 3 eexists.
        split.
        { unfold rec_up_exit_station. do 20 eexists.
          repeat (split; [eassumption | ]). eassumption. }
        split.
        { unfold rec_up_next_station, rec_up_rebuilt. right.
          exists ip0. eexists.
          split; [reflexivity | ]. split; [reflexivity | ].
          split; eassumption. }
        exact H. }
      { rnorm H. rewrite run_ret_bind in H. rnorm H. rsub in H as a13 z18 Z20.
        exists rw, p1, q1, a10, p0, a12, u, q0, z17. do 3 eexists.
        split.
        { unfold rec_up_exit_station. do 20 eexists.
          repeat (split; [eassumption | ]). eassumption. }
        split.
        { unfold rec_up_next_station, rec_up_rebuilt. left.
          split; [reflexivity | ]. split; [reflexivity | eassumption]. }
        exact H. } }
    { (* No handler is left. *)
      right. rnorm H. rsub in H as a3 z4 Z6.
      exists a3, z4.
      split; [ | exact H].
      unfold rec_up_last_station. eexists. split; eassumption. } }
  (* THE CONTINUATION OF THE LOOP. *)
  intros ip rebuilt uacc_k m w0 r1 t1 H. rnorm H.
  cbn [LCu.rebuild_continuation_handlers_loop] in H.
  unfold LCu.prepare_to_rebuild_body in H.
  cbv beta iota zeta delta [seq] in H.
  cbn [LCu.handler LCu.handler_expr LCu.name_occurrences_of_handler
    LCu.cost_metrics_of_handler LCu.simplified_body_
    LCu.handlers_from_the_inside_to_the_outside
    LCu.name_occurrences_of_subsequent_exprs
    LCu.cost_metrics_of_subsequent_exprs LCu.uenv_of_subsequent_exprs
    LCu.handlers_from_the_inside_to_the_outside_
    LCu.name_occurrences_of_subsequent_exprs_
    LCu.cost_metrics_of_subsequent_exprs_ LCu.uenv_of_subsequent_exprs_] in H.
  repeat rewrite run_bind_assoc in H. rsub in H as a3 z3 Z5.
  rsub in H as a4 z4 Z6.
  exists a4, z4. eexists.
  split.
  { unfold rec_up_body_station. do 2 eexists. split; eassumption. }
  split.
  { (* The local function on the rest runs as [rebuild_expr] one unit
       above on [se_b]. *)
    cbn [SimplifyPort.Simplify_expr.rebuild_expr].
    rewrite (match_t_parts X HX). rewrite Hseb. cbv beta iota zeta.
    exact H. }
  clear H.
  (* THE CALLBACK OF THE BODY'S REBUILDING. *)
  intros re_b uacc_e0 pp x0 r2 t2 H. rnorm H.
  unfold LCu.rebuild_let_cont_ in H. cbv beta iota zeta delta [seq] in H.
  cbn [LCu.handler LCu.handler_expr LCu.name_occurrences_of_handler
    LCu.cost_metrics_of_handler LCu.simplified_body_
    LCu.handlers_from_the_inside_to_the_outside
    LCu.name_occurrences_of_subsequent_exprs
    LCu.cost_metrics_of_subsequent_exprs LCu.uenv_of_subsequent_exprs
    LCu.handlers_from_the_inside_to_the_outside_
    LCu.name_occurrences_of_subsequent_exprs_
    LCu.cost_metrics_of_subsequent_exprs_ LCu.uenv_of_subsequent_exprs_] in H.
  rsub in H as a5 z5 Z7. rsub in H as a6 z6 Z8. rsub in H as a7 z7 Z9.
  repeat rewrite run_bind_assoc in H. rsub in H as a8 z8 Z10.
  rsub in H as a9 z9 Z11. rsub in H as a10 z10 Z12. rsub in H as a11 z11 Z13.
  rsub in H as a12 z12 Z14. rsub in H as a13 z13 Z15.
  rsub in H as a14 z14 Z16. repeat rewrite run_bind_assoc in H.
  rsub in H as a15 z15 Z17. rsub in H as a16 z16 Z18.
  repeat rewrite run_bind_assoc in H. rsub in H as a17 z17 Z19.
  rsub in H as a18 z18 Z20. rsub in H as a19 z19 Z21.
  exists a9, a19, z19.
  split; [ | exact H].
  unfold rec_up_end_station. do 27 eexists.
  repeat (split; [eassumption | ]). eassumption.
Qed.
