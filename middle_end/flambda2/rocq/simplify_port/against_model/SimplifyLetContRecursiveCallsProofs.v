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

(* CR mshinwell: the proof of [simplify_let_cont_recursive_calls] writes
   out ONE RECORD THAT THE TEXT MAKES, in an assertion: the data of
   three fields ([denv_for_join], [prior_lifted_constants],
   [handlers__]) that [simplify_let_cont0] of Simplify_let_cont_expr.v
   makes (its lines 2711 to 2713) and that
   [after_downwards_traversal_of_body] gives to [simplify_handlers].
   Nothing else of that text is written out here: the proofs step
   through it by its names. Simplify_let_cont_expr.v follows
   middle_end/flambda2/simplify/simplify_let_cont_expr.ml (Git blob
   1e6776fc47b1065bac6f7441cda8d138509731a2; there the record is made at
   line 1983), a file under the compiler's licence (LGPL-2.1 with the
   special exception on linking, the file LICENSE at the root of this
   repository). The head above is the MIT head of this folder. Which
   notice should this file carry: the donor's head, this one, or both
   with separately scoped notices? *)

(* THE PROOFS OF THE TWO STATEMENTS OF
   SimplifyLetContRecursiveCallsSpec.v
   ([simplify_single_recursive_handler_calls],
   [simplify_let_cont_recursive_calls]): the text of
   [simplify_let_cont] on a recursive [Let_cont], of
   [split_recursive_let_cont], [simplify_let_cont0],
   [after_downwards_traversal_of_body], [simplify_handlers],
   [simplify_recursive_handlers] and its loop,
   [simplify_single_recursive_handler], [simplify_handler],
   [after_downwards_traversal_of_body_and_handlers] and
   [specialize_continuation_if_needed], taken apart call by call at
   the fuel of each run.

   NO FACT OF THE STATES IS USED OR PROVED: each computation is taken
   by the tactic [rsub] of SimplifyLetContToBodyTraceProofs.v, which
   says of a sub-expression that it returned, at the fuel, from the
   state where the one before ended; a value returned is taken by the
   lemmas [run_ret_bind] and [run_ret_inv] of that file, a grouping
   of computations by its [run_bind_assoc], the fuel read by its
   [run_get_fuel_bind]. A BRANCH THAT IS OUT OF FUEL is closed by
   [rec_out_of_fuel], below. NO TACTIC IS DEFINED HERE.

   HOW THE SCRIPT WAS MADE: the steps were found by an exploration
   with tactics of its own, which printed each step that it made; a
   script wrote those steps out as the lines below. The exploration
   is not a file of this unit, and nothing here depends on it: what
   is checked is this file.

   THE LOOP. The loop of [simplify_recursive_handlers] is the local
   function of the text; the proof gives it to the statement as it
   stands in the hypothesis (no line writes it out), and one turn is
   one unfolding of it at a fuel [More g']. The turn of a handler is
   the first statement at the loop's own continuation.

   The proofs step through the Rocq text of Simplify by the names of
   that text. They write out no function of it, and ONE RECORD THAT
   THE TEXT MAKES: the data that [after_downwards_traversal_of_body]
   gives to [simplify_handlers] (three fields), in the second proof.
   The CR above is for it. *)

From Stdlib Require Import ZArith List Bool.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.Simplify_expr SimplifyPort.Simplify_let_cont_expr.
From SimplifyPort.decl Require Simplify_common Downwards_acc Flambda
  Simplified_expr.
From SimplifyPortAgainstModel Require Import SimplifyLetContToBodyTraceSpec
  SimplifyLetContToBodyTraceProofs SimplifyLetContRecursiveCallsSpec.
Import ListNotations.

(* A computation that is out of fuel does not return. *)
Lemma rec_out_of_fuel {A : Type} (n : nat) (s : ocaml_state) (r : A)
    (s' : ocaml_state) :
  run (@out_of_fuel A) n s = Returned r s' -> False.
Proof. intro H. cbv [run out_of_fuel] in H. discriminate H. Qed.

Theorem simplify_single_recursive_handler_calls : simplify_single_recursive_handler_calls_statement.
Proof.
  intros gk f1 cue ip c all_conts common dacc cont hp hh hc K p x1 r2 t2 H.
  destruct gk as [ | g5].
  { cbn [LCx.simplify_single_recursive_handler] in H.
    exact (False_ind _ (rec_out_of_fuel _ _ _ _ H)). }
  cbn [LCx.simplify_single_recursive_handler] in H.
  cbv beta iota zeta delta [seq] in H.
  cbn [LCx.body LCx.handlers_ LCx.denv_for_join LCx.prior_lifted_constants
    LCx.handlers__ LCx.original LCx.params LCx.simplified_handler
    LCx.is_exn_handler LCx.is_cold LCx.continuations_used LCx.unbox_decisions
    LCx.extra_params_and_args LCx.after_downwards_traversal_of_body_
    LCx.cont_uses_env_after_body LCx.dacc_after_body LCx.simplified_body
    LCx.cont_uses_env LCx.at_unit_toplevel LCx.consts_lifted_during_body
    LCx.consts_lifted_after_fork LCx.lifted_params LCx.invariant_params
    LCx.invariant_extra_params_and_args LCx.handlers] in H.
  rewrite run_ret_bind in H. rnorm H. repeat rewrite run_bind_assoc in H.
  rsub in H as a z Z. rsub in H as a0 z0 Z0. rsub in H as a1 z1 Z1.
  rsub in H as a2 z2 Z2.
  rsub in H as a3 z3 Z3. rsub in H as a4 z4 Z4.
  repeat rewrite run_bind_assoc in H. rsub in H as a5 z5 Z5.
  rsub in H as a6 z6 Z6. rsub in H as a7 z7 Z7.
  repeat rewrite run_bind_assoc in H. rsub in H as a8 z8 Z8.
  rsub in H as a9 z9 Z9. repeat rewrite run_bind_assoc in H.
  rsub in H as a10 z10 Z10. destruct a10 as [p0 q]. rnorm H.
  rewrite run_ret_bind in H. rnorm H. rsub in H as a10 z11 Z11.
  destruct g5 as [ | g6].
  { cbn [LCx.simplify_handler] in H.
    exact (False_ind _ (rec_out_of_fuel _ _ _ _ H)). }
  cbn [LCx.simplify_handler] in H. cbv beta iota zeta delta [seq] in H.
  cbn [LCx.body LCx.handlers_ LCx.denv_for_join LCx.prior_lifted_constants
    LCx.handlers__ LCx.original LCx.params LCx.simplified_handler
    LCx.is_exn_handler LCx.is_cold LCx.continuations_used LCx.unbox_decisions
    LCx.extra_params_and_args LCx.after_downwards_traversal_of_body_
    LCx.cont_uses_env_after_body LCx.dacc_after_body LCx.simplified_body
    LCx.cont_uses_env LCx.at_unit_toplevel LCx.consts_lifted_during_body
    LCx.consts_lifted_after_fork LCx.lifted_params LCx.invariant_params
    LCx.invariant_extra_params_and_args LCx.handlers] in H.
  repeat rewrite run_bind_assoc in H. rsub in H as a11 z12 Z12.
  rsub in H as a12 z13 Z13. repeat rewrite run_bind_assoc in H.
  rsub in H as a13 z14 Z14. repeat rewrite run_bind_assoc in H.
  rsub in H as a14 z15 Z15. rsub in H as a15 z16 Z16.
  repeat rewrite run_bind_assoc in H. rsub in H as a16 z17 Z17.
  repeat rewrite run_bind_assoc in H. rsub in H as a17 z18 Z18.
  rsub in H as a18 z19 Z19.
  do 5 eexists.
  split.
  { unfold rec_enter_station. do 39 eexists.
    repeat (split; [eassumption | ]). eassumption. }
  split; [exact H | ].
  clear H. intros dacc_ah se_h qq y0 r3 t3 H. rnorm H.
  repeat rewrite run_bind_assoc in H. rsub in H as a19 z20 Z20.
  rsub in H as a20 z21 Z21. rsub in H as a21 z22 Z22.
  rsub in H as a22 z23 Z23. rsub in H as a23 z24 Z24.
  repeat rewrite run_bind_assoc in H. rsub in H as a24 z25 Z25.
  rsub in H as a25 z26 Z26.
  do 4 eexists.
  split.
  { unfold rec_exit_station. do 10 eexists.
    repeat (split; [eassumption | ]). eassumption. }
  exact H.
Qed.

Theorem simplify_let_cont_recursive_calls : simplify_let_cont_recursive_calls_statement.
Proof.
  intros f1 dacc handlers dtu n s out s' Hcreate Hrec H.
  unfold LCx.simplify_let_cont, LCx.split_recursive_let_cont,
    LCx.simplify_let_cont0 in H.
  cbv beta iota zeta delta [seq] in H.
  cbn [LCx.body LCx.handlers_ LCx.denv_for_join LCx.prior_lifted_constants
    LCx.handlers__ LCx.original LCx.params LCx.simplified_handler
    LCx.is_exn_handler LCx.is_cold LCx.continuations_used LCx.unbox_decisions
    LCx.extra_params_and_args LCx.after_downwards_traversal_of_body_
    LCx.cont_uses_env_after_body LCx.dacc_after_body LCx.simplified_body
    LCx.cont_uses_env LCx.at_unit_toplevel LCx.consts_lifted_during_body
    LCx.consts_lifted_after_fork LCx.lifted_params LCx.invariant_params
    LCx.invariant_extra_params_and_args LCx.handlers] in H.
  repeat rewrite run_bind_assoc in H. rsub in H as a z Z.
  destruct a as [p q r]. rnorm H. repeat rewrite run_bind_assoc in H.
  rsub in H as a z0 Z0. rsub in H as a0 z1 Z1.
  repeat rewrite run_bind_assoc in H. rsub in H as a1 z2 Z2.
  repeat rewrite run_bind_assoc in H. rsub in H as a2 z3 Z3.
  rewrite run_ret_bind in H. rnorm H. repeat rewrite run_bind_assoc in H.
  rsub in H as a3 z4 Z4. rewrite run_ret_bind in H. rnorm H.
  rsub in H as a4 z5 Z5. destruct a4 as [p0 q0]. rnorm H.
  rsub in H as a4 z6 Z6. repeat rewrite run_bind_assoc in H.
  rsub in H as a5 z7 Z7. rsub in H as a6 z8 Z8. rsub in H as a7 z9 Z9.
  rsub in H as a8 z10 Z10. repeat rewrite run_bind_assoc in H.
  rsub in H as a9 z11 Z11. rsub in H as a10 z12 Z12.
  repeat rewrite run_bind_assoc in H. rsub in H as a11 z13 Z13.
  repeat rewrite run_bind_assoc in H. rsub in H as a12 z14 Z14.
  repeat rewrite run_bind_assoc in H. rsub in H as a13 z15 Z15.
  repeat rewrite run_bind_assoc in H. rsub in H as a14 z16 Z16.
  repeat rewrite run_bind_assoc in H. rsub in H as a15 z17 Z17.
  rsub in H as a16 z18 Z18. repeat rewrite run_bind_assoc in H.
  rsub in H as a17 z19 Z19. repeat rewrite run_bind_assoc in H.
  rsub in H as a18 z20 Z20.
  pose proof (Hcreate _ _ _ _ _ _ _ _ Z4) as Eoh. subst a3.
  assert
    (Hpre : rec_prefix_station dacc handlers n s p q a2 p0 q0 a6 a7 a16 a17
              z19).
  { unfold rec_prefix_station, rec_handlers. do 34 eexists.
    repeat (split; [eassumption | ]). eassumption. }
  pose proof (Hrec _ _ _ _ _ _ _ _ _ _ Hpre _ _ Z20) as Er. subst a18.
  rnorm H.
  rewrite run_ret_bind in H. rnorm H. rsub in H as a3 z21 Z21.
  rsub in H as a18 z22 Z22.
  repeat rewrite run_bind_assoc in H. rsub in H as a19 z23 Z23.
  rsub in H as a20 z24 Z24. rsub in H as a21 z25 Z25.
  rewrite run_get_fuel_bind in H. rnorm H.
  exists p, q, a2, p0, q0, a6, a7, a16, a17, z19. do 3 eexists.
  split; [exact Hpre | ].
  split.
  { unfold rec_body_station, rec_handlers. do 9 eexists.
    repeat (split; [eassumption | ]). eassumption. }
  split; [exact H | ].
  clear H. intros dacc_ab se_b m w0 r1 t1 Hnl H. rnorm H.
  destruct (fuel_of_nat n) as [ | g1].
  { cbn [LCx.after_downwards_traversal_of_body] in H.
    exact (False_ind _ (rec_out_of_fuel _ _ _ _ H)). }
  cbn [LCx.after_downwards_traversal_of_body] in H.
  cbv beta iota zeta delta [seq] in H.
  cbn [LCx.body LCx.handlers_ LCx.denv_for_join LCx.prior_lifted_constants
    LCx.handlers__ LCx.original LCx.params LCx.simplified_handler
    LCx.is_exn_handler LCx.is_cold LCx.continuations_used LCx.unbox_decisions
    LCx.extra_params_and_args LCx.after_downwards_traversal_of_body_
    LCx.cont_uses_env_after_body LCx.dacc_after_body LCx.simplified_body
    LCx.cont_uses_env LCx.at_unit_toplevel LCx.consts_lifted_during_body
    LCx.consts_lifted_after_fork LCx.lifted_params LCx.invariant_params
    LCx.invariant_extra_params_and_args LCx.handlers] in H.
  rsub in H as a22 z26 Z26.
  assert
    (Hh :
      run
        (LCx.simplify_handlers g1
           (SimplifyPort.Simplify_expr.simplify_expr f1) dtu a7 se_b
           {| LCx.denv_for_join := a7; LCx.prior_lifted_constants := q0;
              LCx.handlers__ := rec_handlers p a2 |}
           dacc_ab)
        m z26
      = Returned r1 t1).
  { destruct a22 as [rs | ak ab au | lk];
      [exact H | exact H | exact (False_ind _ (Hnl _ _ lk Z26 eq_refl))]. }
  clear H. rename Hh into H.
  destruct g1 as [ | g2].
  { cbn [LCx.simplify_handlers] in H.
    exact (False_ind _ (rec_out_of_fuel _ _ _ _ H)). }
  cbn [LCx.simplify_handlers] in H. unfold rec_handlers in H.
  cbv beta iota zeta delta [seq] in H.
  cbn [LCx.body LCx.handlers_ LCx.denv_for_join LCx.prior_lifted_constants
    LCx.handlers__ LCx.original LCx.params LCx.simplified_handler
    LCx.is_exn_handler LCx.is_cold LCx.continuations_used LCx.unbox_decisions
    LCx.extra_params_and_args LCx.after_downwards_traversal_of_body_
    LCx.cont_uses_env_after_body LCx.dacc_after_body LCx.simplified_body
    LCx.cont_uses_env LCx.at_unit_toplevel LCx.consts_lifted_during_body
    LCx.consts_lifted_after_fork LCx.lifted_params LCx.invariant_params
    LCx.invariant_extra_params_and_args LCx.handlers] in H.
  rsub in H as a23 z27 Z27. destruct a23 as [p1 q1]. rnorm H.
  rsub in H as a23 z28 Z28. rsub in H as a24 z29 Z29.
  repeat rewrite run_bind_assoc in H. rsub in H as a25 z30 Z30.
  rsub in H as a26 z31 Z31. rsub in H as a27 z32 Z32.
  repeat rewrite run_bind_assoc in H. rsub in H as a28 z33 Z33.
  rsub in H as a29 z34 Z34. repeat rewrite run_bind_assoc in H.
  rsub in H as a30 z35 Z35. rsub in H as a31 z36 Z36.
  repeat rewrite run_bind_assoc in H. rsub in H as a32 z37 Z37.
  repeat rewrite run_bind_assoc in H. rsub in H as a33 z38 Z38.
  rsub in H as a34 z39 Z39. rsub in H as a35 z40 Z40.
  rsub in H as a36 z41 Z41. rsub in H as a37 z42 Z42.
  rsub in H as a38 z43 Z43. destruct a38 as [p2 q2 r0 u]. rnorm H.
  repeat rewrite run_bind_assoc in H. rsub in H as a38 z44 Z44.
  rewrite run_ret_bind in H. rnorm H. rsub in H as a39 z45 Z45.
  rsub in H as a40 z46 Z46. rsub in H as a41 z47 Z47.
  rsub in H as a42 z48 Z48. rsub in H as a43 z49 Z49.
  destruct g2 as [ | g3].
  { cbn [LCx.simplify_recursive_handlers] in Z49.
    exact (False_ind _ (rec_out_of_fuel _ _ _ _ Z49)). }
  cbn [LCx.simplify_recursive_handlers] in Z49.
  destruct (run_ret_inv _ _ _ _ _ Z49) as [EL Ez]. subst a43 z49.
  clear Z49.
  exists g3. do 11 eexists.
  split.
  { unfold rec_handlers_station, rec_handlers. do 40 eexists.
    repeat (split; [eassumption | ]). eassumption. }
  split; [exact H | ].
  clear H. intros fl c cue reach done hs dacc_l pp x0 r2 t2 Hnolift Hnospec H.
  destruct fl as [ | g4].
  { rnorm H. exact (False_ind _ (rec_out_of_fuel _ _ _ _ H)). }
  exists g4. split; [reflexivity | ].
  rnorm H. cbv beta iota zeta delta [seq] in H.
  cbn [LCx.body LCx.handlers_ LCx.denv_for_join LCx.prior_lifted_constants
    LCx.handlers__ LCx.original LCx.params LCx.simplified_handler
    LCx.is_exn_handler LCx.is_cold LCx.continuations_used LCx.unbox_decisions
    LCx.extra_params_and_args LCx.after_downwards_traversal_of_body_
    LCx.cont_uses_env_after_body LCx.dacc_after_body LCx.simplified_body
    LCx.cont_uses_env LCx.at_unit_toplevel LCx.consts_lifted_during_body
    LCx.consts_lifted_after_fork LCx.lifted_params LCx.invariant_params
    LCx.invariant_extra_params_and_args LCx.handlers] in H.
  rsub in H as a43 z49 Z49.
  destruct a43 as [cont | ].
  { left. rnorm H.
    rsub in H as a43 z50 Z50. rsub in H as a44 z51 Z51.
    destruct a44 as [hp hh hc].
    destruct (simplify_single_recursive_handler_calls _ _ _ _ _ _ _ _ _ _ _
                _ _ _ _ _ _ H)
      as (cold & decisions & dacc_h & x2 & cbh & Hen & Hrun & Hcb).
    exists cont, a43, hp, hh, hc, z51, cold, decisions, dacc_h, x2, cbh.
    split.
    { unfold rec_pick_station. do 2 eexists.
      repeat (split; [eassumption | ]). eassumption. }
    split; [exact Hen | ].
    split; [exact Hrun | ].
    intros dacc_ah se_h qq y0 r3 t3 Hx.
    destruct (Hcb dacc_ah se_h qq y0 r3 t3 Hx)
      as (dacc_x & cue1 & used1 & y1 & Hex & Hk).
    clear H. rename Hk into H. unfold rec_rebuild in H. rnorm H.
    cbv beta iota zeta delta [seq] in H.
    cbn [LCx.body LCx.handlers_ LCx.denv_for_join LCx.prior_lifted_constants
      LCx.handlers__ LCx.original LCx.params LCx.simplified_handler
      LCx.is_exn_handler LCx.is_cold LCx.continuations_used
      LCx.unbox_decisions LCx.extra_params_and_args
      LCx.after_downwards_traversal_of_body_ LCx.cont_uses_env_after_body
      LCx.dacc_after_body LCx.simplified_body LCx.cont_uses_env
      LCx.at_unit_toplevel LCx.consts_lifted_during_body
      LCx.consts_lifted_after_fork LCx.lifted_params LCx.invariant_params
      LCx.invariant_extra_params_and_args LCx.handlers] in H.
    rsub in H as a44 z52 Z52. destruct a44 as [p3 q3]. rnorm H.
    rsub in H as a44 z53 Z53. rsub in H as a45 z54 Z54.
    repeat rewrite run_bind_assoc in H. rsub in H as a46 z55 Z55.
    rsub in H as a47 z56 Z56. rsub in H as a48 z57 Z57.
    exists dacc_x, cue1, used1, y1. do 6 eexists.
    split; [exact Hex | ].
    split.
    { unfold rec_next_station, rec_rebuild. do 7 eexists.
      repeat (split; [eassumption | ]). eassumption. }
    exact H. }
  { right. rnorm H.
    rsub in H as a43 z50 Z50.
    destruct g4 as [ | g5].
    { cbn [LCx.after_downwards_traversal_of_body_and_handlers] in H.
      exact (False_ind _ (rec_out_of_fuel _ _ _ _ H)). }
    cbn [LCx.after_downwards_traversal_of_body_and_handlers] in H.
    cbv beta iota zeta delta [seq] in H.
    cbn [LCx.body LCx.handlers_ LCx.denv_for_join LCx.prior_lifted_constants
      LCx.handlers__ LCx.original LCx.params LCx.simplified_handler
      LCx.is_exn_handler LCx.is_cold LCx.continuations_used
      LCx.unbox_decisions LCx.extra_params_and_args
      LCx.after_downwards_traversal_of_body_ LCx.cont_uses_env_after_body
      LCx.dacc_after_body LCx.simplified_body LCx.cont_uses_env
      LCx.at_unit_toplevel LCx.consts_lifted_during_body
      LCx.consts_lifted_after_fork LCx.lifted_params LCx.invariant_params
      LCx.invariant_extra_params_and_args LCx.handlers] in H.
    rsub in H as a44 z51 Z51. destruct a44 as [p3 q3]. rnorm H.
    pose proof (Hnolift _ _ _ _ _ _ Z49 Z50 Z51) as El. subst q3. rnorm H.
    rewrite run_ret_bind in H. rnorm H. rsub in H as a44 z52 Z52.
    destruct g5 as [ | g6].
    { cbn [LCx.down_to_up_for_lifted_continuations] in Z52.
      exact (False_ind _ (rec_out_of_fuel _ _ _ _ Z52)). }
    cbn [LCx.down_to_up_for_lifted_continuations] in Z52.
    destruct (run_ret_inv _ _ _ _ _ Z52) as [Ed Ez]. subst a44 z52.
    clear Z52.
    cbn [LCx.specialize_continuation_if_needed] in H.
    cbv beta iota zeta delta [seq] in H.
    cbn [LCx.body LCx.handlers_ LCx.denv_for_join LCx.prior_lifted_constants
      LCx.handlers__ LCx.original LCx.params LCx.simplified_handler
      LCx.is_exn_handler LCx.is_cold LCx.continuations_used
      LCx.unbox_decisions LCx.extra_params_and_args
      LCx.after_downwards_traversal_of_body_ LCx.cont_uses_env_after_body
      LCx.dacc_after_body LCx.simplified_body LCx.cont_uses_env
      LCx.at_unit_toplevel LCx.consts_lifted_during_body
      LCx.consts_lifted_after_fork LCx.lifted_params LCx.invariant_params
      LCx.invariant_extra_params_and_args LCx.handlers] in H.
    rsub in H as a44 z52 Z52.
    assert (Hep : rec_end_prefix_station a24 reach dacc_l pp x0 p3 z51).
    { unfold rec_end_prefix_station. do 3 eexists.
      repeat (split; [eassumption | ]). eassumption. }
    destruct a44 as [[sc sh] | ].
    { rnorm H.
      rsub in H as a44 z53 Z53. rsub in H as a45 z54 Z54.
      pose proof (Hnospec _ _ _ _ _ _ _ _ _ Hep Z52 Z53 Z54) as Em.
      subst a45. rnorm H.
      rsub in H as a45 z55 Z55. rsub in H as a46 z56 Z56.
      rsub in H as a47 z57 Z57. rsub in H as a48 z58 Z58.
      rsub in H as a49 z59 Z59. rsub in H as a50 z60 Z60.
      rsub in H as a51 z61 Z61. repeat rewrite run_bind_assoc in H.
      rsub in H as a52 z62 Z62. rewrite run_ret_bind in H. rnorm H.
      rsub in H as a53 z63 Z63.
      exists p3, z51. do 4 eexists.
      split; [exact Hep | ].
      split.
      { right. exists sc, sh. do 3 eexists.
        split; [eassumption | split; eassumption]. }
      split.
      { unfold rec_end_station, rec_data, rec_handlers. do 15 eexists.
        repeat (split; [eassumption | ]). eassumption. }
      exact H. }
    { rnorm H.
      rsub in H as a44 z53 Z53. rsub in H as a45 z54 Z54.
      rsub in H as a46 z55 Z55. rsub in H as a47 z56 Z56.
      rsub in H as a48 z57 Z57. rsub in H as a49 z58 Z58.
      rsub in H as a50 z59 Z59. repeat rewrite run_bind_assoc in H.
      rsub in H as a51 z60 Z60. rewrite run_ret_bind in H. rnorm H.
      rsub in H as a52 z61 Z61.
      exists p3, z51. do 4 eexists.
      split; [exact Hep | ].
      split; [left; eassumption | ].
      split.
      { unfold rec_end_station, rec_data, rec_handlers. do 15 eexists.
        repeat (split; [eassumption | ]). eassumption. }
      exact H. } }
Qed.
