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

(* THE PROOF OF THE STATEMENT OF SimplifyLetContRebuildCallsSpec.v
   ([rebuild_let_cont_calls]): the text of [rebuild_expr], of
   [rebuild_let_cont], [prepare_to_rebuild_handlers],
   [rebuild_continuation_handlers_loop],
   [rebuild_single_non_recursive_handler], [prepare_to_rebuild_body]
   and [rebuild_let_cont_], taken apart call by call at the fuel of
   each run.

   NO FACT OF THE STATES IS USED OR PROVED: each computation is taken
   by the tactic [rsub] of SimplifyLetContToBodyTraceProofs.v, which
   says of a sub-expression that it returned, at the fuel, from the
   state where the one before ended; a value returned is taken by
   the lemmas [run_ret_bind] and [run_ret_inv] of that file, a
   grouping of computations by its [run_bind_assoc]. THREE BRANCHES
   ARE CLOSED BY WHAT DOES NOT RETURN: a run out of fuel, twice
   ([out_of_fuel_no_return], below), and the fatal error of the text
   at a handler whose rewrite has invariant parameters
   ([fatal_errorf_args_never_returns], Kit_laws.v). NO TACTIC IS
   DEFINED HERE.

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
  SimplifyLetContRebuildCallsSpec.
Import ListNotations.

(* A computation that is out of fuel does not return. *)
Lemma out_of_fuel_no_return {A : Type} (n : nat) (s : ocaml_state) (r : A)
    (s' : ocaml_state) :
  run (@out_of_fuel A) n s = Returned r s' -> False.
Proof. intro H. cbv [run out_of_fuel] in H. discriminate H. Qed.

Theorem rebuild_let_cont_calls : rebuild_let_cont_calls_statement.
Proof.
  intros X f se uacc ar n s out s' rest t r c atl cont params0 sh is_cold0
    epa0 iepa0 rids oip iep se_b HX [Hel1 Hel2] Htext Hse Hseb H.
  (* Two units of fuel: [rebuild_expr], then its local function. *)
  destruct f as [ | f1].
  { cbn [SimplifyPort.Simplify_expr.rebuild_expr] in H.
    exact (False_ind _ (out_of_fuel_no_return _ _ _ _ H)). }
  cbn [SimplifyPort.Simplify_expr.rebuild_expr] in H.
  rewrite (match_t_parts X HX) in H. rewrite Hse in H. rnorm H.
  destruct f1 as [ | g].
  { rnorm H. exact (False_ind _ (out_of_fuel_no_return _ _ _ _ H)). }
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
  rsub in H as no1 v1 R1. rsub in H as cm1 v2 R2. rsub in H as ue1 v3 R3.
  unfold one_inlinable_handler in H.
  rewrite Hel1 in H. rnorm H.
  cbn [LCu.rebuild_continuation_handlers_loop] in H.
  unfold LCu.rebuild_single_non_recursive_handler in H.
  repeat rewrite run_bind_assoc in H.
  rsub in H as uacc1 v4 R4. rsub in H as uacc2 v5 R5.
  rewrite Hel2 in H. rnorm H.
  rsub in H as params v6 R6. rsub in H as epa v R7.
  exists g, no1, cm1, ue1, params, epa, v, uacc2.
  eexists.
  split; [reflexivity | ].
  split.
  { exists v1, v2, v3, uacc1, v4, v5, v6.
    repeat (split; [eassumption | ]). exact R7. }
  split; [exact H | ].
  clear H.
  (* THE CALLBACK OF THE HANDLER'S REBUILDING. *)
  intros re_h uacc_h m w0 r1 t1 H. rnorm H.
  rsub in H as q w1 S1. destruct q as [handler1 uacc3 free_names cost].
  rnorm H.
  repeat rewrite run_bind_assoc in H.
  rsub in H as epa1 w2 S2.
  repeat rewrite run_bind_assoc in H.
  rsub in H as epa2 w3 S3. rsub in H as epa3 w4 S4.
  rewrite run_ret_bind in H. rnorm H.
  rsub in H as removed w5 S5.
  repeat rewrite run_bind_assoc in H.
  rsub in H as required w6 S6. rewrite run_ret_bind in H. rnorm H.
  rsub in H as rw w7 S7.
  rsub in H as pu w8 S8. destruct pu as [inv used]. rnorm H.
  unfold seq in H.
  repeat rewrite run_bind_assoc in H.
  rsub in H as emp w9 S9.
  destruct emp; cbn [negb] in H; rnorm H.
  2: { destruct (run_bind_inv _ _ _ _ _ _ H) as (a & sa & Xf & _).
       exact (False_ind _ (fatal_errorf_args_never_returns _ _ _ _ _ _ Xf)). }
  rewrite run_ret_bind in H. rnorm H.
  repeat rewrite run_bind_assoc in H.
  rsub in H as unused w10 S10. rsub in H as phantom w11 S11.
  rsub in H as hu w12 S12. destruct hu as [handler2 uacc4]. rnorm H.
  rsub in H as fnh w13 S13.
  rsub in H as handler3 w14 S14.
  rsub in H as is_cold w15 S15.
  repeat rewrite run_bind_assoc in H.
  rsub in H as art w16 S16. rsub in H as ch w17 S17.
  rsub in H as free_names2 w18 S18.
  rsub in H as uacc5 w19 S19.
  rsub in H as uenv w20 S20.
  cbn [negb assert_] in H.
  rewrite run_bind_assoc in H. rewrite run_ret_bind in H. rnorm H.
  rsub in H as uenv2 w21 S21.
  rsub in H as uacc_b w22 S22.
  rnorm H.
  cbn [LCu.rebuild_continuation_handlers_loop] in H. rnorm H.
  unfold LCu.prepare_to_rebuild_body in H.
  repeat rewrite run_bind_assoc in H.
  rsub in H as uacc_b1 w23 S23. rsub in H as uacc_b2 w S24.
  rnorm H.
  exists w, uacc_b2. eexists.
  split.
  { exists handler1, uacc3, free_names, cost, w1, epa1, w2, epa2, w3, epa3,
      w4, removed, w5, required, w6, rw, w7, inv, used, w8, w9, unused,
      w10, phantom, w11, handler2, uacc4, w12, fnh, w13, handler3, w14,
      is_cold, w15, art, w16, ch, w17, free_names2, w18, uacc5, w19, uenv,
      w20, uenv2, w21, uacc_b, w22, uacc_b1, w23.
    repeat (split; [eassumption | ]). exact S24. }
  split.
  { (* The local function on the rest runs as [rebuild_expr] one unit
       above on [se_b]. *)
    cbn [SimplifyPort.Simplify_expr.rebuild_expr].
    rewrite (match_t_parts X HX). rewrite Hseb. cbv beta iota zeta.
    exact H. }
  clear H.
  (* THE CALLBACK OF THE BODY'S REBUILDING. *)
  intros re_b uacc_e0 p x0 r2 t2 Hzero H. rnorm H.
  unfold LCu.rebuild_let_cont_ in H.
  rsub in H as no_b x1 E1. rsub in H as cm_b x2 E2.
  cbv beta iota zeta in H.
  cbn [LCu.handlers_from_the_inside_to_the_outside_] in H.
  cbv beta iota zeta in H.
  rsub in H as num x3 E3.
  pose proof (Hzero no_b x1 cm_b x2 num x3 E1 E2 E3) as Ez. subst num.
  rsub in H as traps x4 E4.
  rewrite run_ret_bind in H. rnorm H.
  rsub in H as no_b2 x5 E5.
  rewrite run_ret_bind in H. rnorm H.
  cbn [LCu.name_occurrences_of_subsequent_exprs_
         LCu.cost_metrics_of_subsequent_exprs_
         LCu.uenv_of_subsequent_exprs_] in H.
  repeat rewrite run_bind_assoc in H.
  rsub in H as no_all x6 E6. rsub in H as uacc_1 x7 E7.
  repeat rewrite run_bind_assoc in H.
  rsub in H as cm_all x8 E8. rsub in H as uacc_2 x9 E9.
  rsub in H as uacc_e x E10.
  exists x, uacc_e.
  split; [ | exact H].
  exists no_b, x1, cm_b, x2, x3, traps, x4, no_b2, x5, no_all, x6, uacc_1, x7,
    cm_all, x8, uacc_2, x9.
  repeat (split; [eassumption | ]). exact E10.
Qed.
