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

(* CR mshinwell: ONE ASSERTION OF THE PROOF BELOW WRITES OUT A MATCH
   OF Simplify_let_cont_expr.v (the three arms on the count of the
   continuation in the body, lines 693 to 696 of that file, in
   [rebuild_let_cont_]), to say that it is its second answer where
   the count is not zero. That file follows
   middle_end/flambda2/simplify/simplify_let_cont_expr.ml (Git blob
   1e6776fc47b1065bac6f7441cda8d138509731a2), a file under the
   compiler's licence (LGPL-2.1 with the special exception on linking,
   the file LICENSE at the root of this repository). The head above
   is the MIT head of this folder. Which notice should this file
   carry: the donor's head, this one, or both with separately scoped
   notices? *)

(* THE PROOF OF THE STATEMENT OF SimplifyLetContKeptRebuildCallsSpec.v
   ([rebuild_let_cont_kept_calls]): the text of [rebuild_expr], of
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
   ([out_of_fuel_no_return] of SimplifyLetContRebuildCallsProofs.v),
   and the fatal error of the text at a handler whose rewrite has
   invariant parameters ([fatal_errorf_args_never_returns],
   Kit_laws.v). THE TWO CONDITIONS OF THE STATEMENT are used where
   the text branches: [handler_stays_at] gives the three answers of
   the decision, [let_cont_made_at] the count and the answer of the
   test. NO TACTIC IS DEFINED HERE.

   The proof steps through the Rocq text of Simplify by the names of
   that text and writes out no function of it; its one assertion on
   the count is what the CR above is about. *)

From Stdlib Require Import ZArith List Bool.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.Simplify_expr SimplifyPort.Simplify_let_cont_expr.
From SimplifyPort.decl Require Apply_cont_rewrite Apply_cont_rewrite_id
  Are_rebuilding_terms Bound_parameter Bound_parameters Continuation
  Continuation_extra_params_and_args Cost_metrics Flambda Name_occurrences
  Num_occurrences Option Or_unknown Rebuilt_expr Simplified_expr
  Simplify_common Simplify_let_cont_expr Upwards_acc Upwards_env.
From SimplifyPortAgainstModel Require Import SimplifyExprFormsSpec
  SimplifyLetContToBodyTraceSpec SimplifyLetContToBodyTraceProofs
  SimplifyLetContRebuildCallsSpec SimplifyLetContRebuildCallsProofs
  SimplifyLetContKeptRebuildCallsSpec.
Import ListNotations.

Theorem rebuild_let_cont_kept_calls : rebuild_let_cont_kept_calls_statement.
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
  unfold one_kept_handler in H.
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
  exists rw, used, handler3, is_cold, cost, ch, free_names2, uacc5, uenv, w20.
  split.
  { exists handler1, uacc3, free_names, w1, epa1, w2, epa2, w3, epa3, w4,
      removed, w5, required, w6, w7, inv, w8, w9, unused, w10, phantom, w11,
      handler2, uacc4, w12, fnh, w13, w14, w15, art, w16, w17, w18, w19.
    repeat (split; [eassumption | ]). exact S20. }
  intro Hstays.
  (* THE DECISION: the handler stays. *)
  cbn [negb assert_] in H.
  repeat rewrite run_bind_assoc in H.
  rsub in H as tmp1 w21 D1.
  destruct (Hstays tmp1 w21 D1) as [Et1 Hstays2]. subst tmp1.
  repeat rewrite run_bind_assoc in H.
  rsub in H as art2 w22 D2.
  repeat rewrite run_bind_assoc in H.
  rsub in H as invalid w23 D3.
  destruct (Hstays2 art2 w22 invalid w23 D2 D3) as [Ei Hstays3]. subst invalid.
  repeat rewrite run_bind_assoc in H.
  rsub in H as art3 w24 D4.
  repeat rewrite run_bind_assoc in H.
  rsub in H as tmp5 w25 D5.
  pose proof (Hstays3 art3 w24 tmp5 w25 D4 D5) as Et5. subst tmp5.
  rewrite run_ret_bind in H. rnorm H.
  repeat rewrite run_bind_assoc in H.
  rsub in H as art4 w26 D6.
  rsub in H as uenv2 w27 D7.
  rsub in H as uacc_b w28 D8.
  rnorm H.
  cbn [LCu.rebuild_continuation_handlers_loop] in H. rnorm H.
  unfold LCu.prepare_to_rebuild_body in H.
  repeat rewrite run_bind_assoc in H.
  rsub in H as uacc_b1 w29 D9. rsub in H as uacc_b2 w D10.
  rnorm H.
  exists w, uacc_b2. eexists.
  split.
  { exists w21, art2, w22, w23, art3, w24, w25, art4, w26, uenv2, w27, uacc_b,
      w28, uacc_b1, w29.
    repeat (split; [eassumption | ]). exact D10. }
  split.
  { (* The local function on the rest runs as [rebuild_expr] one unit
       above on [se_b]. *)
    cbn [SimplifyPort.Simplify_expr.rebuild_expr].
    rewrite (match_t_parts X HX). rewrite Hseb. cbv beta iota zeta.
    exact H. }
  clear H.
  (* THE CALLBACK OF THE BODY'S REBUILDING. *)
  intros re_b uacc_e0 p x0 r2 t2 Hmade H. rnorm H.
  unfold LCu.rebuild_let_cont_ in H.
  rsub in H as no_b x1 E1. rsub in H as cm_b x2 E2.
  cbv beta iota zeta in H.
  cbn [LCu.handlers_from_the_inside_to_the_outside_] in H.
  cbv beta iota zeta in H.
  rsub in H as num x3 E3.
  destruct (Hmade no_b x1 cm_b x2 num x3 E1 E2 E3) as [Hnz Hmade2].
  rsub in H as traps x4 E4.
  assert
    (Hm :
      match num with
      | SimplifyPort.decl.Num_occurrences.Zero => ret true
      | _ => ret false
      end
      = ret false).
  { destruct num;
      [exact (False_ind _ (Hnz eq_refl)) | reflexivity | reflexivity]. }
  rewrite Hm in H. clear Hm.
  rewrite run_ret_bind in H. rnorm H.
  rsub in H as no_b2 x5 E5.
  rewrite run_bind_assoc in H.
  rsub in H as lh x6 E6.
  pose proof (Hmade2 traps x4 no_b2 x5 lh x6 E4 E5 E6) as El. subst lh.
  rnorm H.
  cbn [LCu.name_occurrences_of_handler LCu.cost_metrics_of_handler
         LCu.handler LCu.handler_expr] in H.
  repeat rewrite run_bind_assoc in H.
  rsub in H as no_u x7 E7.
  repeat rewrite run_bind_assoc in H.
  rsub in H as cm_i x8 E8.
  rsub in H as cm_k x9 E9.
  repeat rewrite run_bind_assoc in H.
  rsub in H as art_e x10 E10.
  rsub in H as re_e x11 E11.
  rewrite run_ret_bind in H. rnorm H.
  cbn [LCu.name_occurrences_of_subsequent_exprs_
         LCu.cost_metrics_of_subsequent_exprs_
         LCu.uenv_of_subsequent_exprs_] in H.
  repeat rewrite run_bind_assoc in H.
  rsub in H as no_all x12 E12. rsub in H as uacc_1 x13 E13.
  repeat rewrite run_bind_assoc in H.
  rsub in H as cm_all x14 E14. rsub in H as uacc_2 x15 E15.
  rsub in H as uacc_e x E16.
  exists x, re_e, uacc_e.
  split; [ | exact H].
  exists no_b, x1, cm_b, x2, num, x3, traps, x4, no_b2, x5, x6, no_u, x7, cm_i,
    x8, cm_k, x9, art_e, x10, x11, no_all, x12, uacc_1, x13, cm_all, x14,
    uacc_2, x15.
  split; [exact E1 | ]. split; [exact E2 | ]. split; [exact E3 | ].
  split; [exact Hnz | ].
  repeat (split; [eassumption | ]). exact E16.
Qed.
