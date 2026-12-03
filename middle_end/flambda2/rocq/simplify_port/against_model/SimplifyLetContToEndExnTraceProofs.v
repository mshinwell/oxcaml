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

(* THE PROOF OF THE STATEMENT OF SimplifyLetContToEndExnTraceSpec.v:
   the third part of the walk of [simplify_let_cont] at a [Let_cont]
   that is not recursive, where the handler stays an exception
   handler; of the run only.

   IT IS THE WALK OF [to_end_same_run]
   (SimplifyLetContToEndTraceProofs.v), by its steps, at the callback
   and the head of this arm. The three lemmas of that file
   ([out_of_fuel_does_not_return], [spec_test_walk], [end_k_walk])
   are applied by their names; none is written again.

   NO FACT OF THE STATES IS USED OR PROVED. NO TACTIC IS DEFINED HERE.
   The walk uses the tactics [rsub], [rret] and [rnorm] of
   SimplifyLetContToBodyTraceProofs.v.

   This file follows no file of the compiler: it steps through the
   Rocq text of Simplify by the names of that text, and writes out no
   function of it. *)

From Stdlib Require Import ZArith List Bool.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.Simplify_expr SimplifyPort.Simplify_let_cont_expr.
From SimplifyPort.decl Require Continuation Continuation_uses
  Continuation_uses_env Downwards_acc Flambda One_continuation_use
  Simplified_expr Simplify_common.
(* The proofs of the first part (its tactics and its lemmas of a
   run), then the files of the second part and of this one, last. *)
From SimplifyPortAgainstModel Require Import
  SimplifyLetContToBodyTraceSpec SimplifyLetContToBodyTraceProofs
  SimplifyLetContToHandlerTextCopy SimplifyLetContToHandlerTraceSpec
  SimplifyLetContToEndTextCopy SimplifyLetContToEndTraceSpec
  SimplifyLetContToEndTraceProofs
  SimplifyLetContToKeptExnHandlerTraceSpec
  SimplifyLetContToEndExnTraceSpec.
Import ListNotations.

(* ======================================================================== *)
(* The walk                                                                 *)
(* ======================================================================== *)

Theorem to_end_exn_same_run : to_end_exn_same_run_statement.
Proof.
  intros c f1 tr ht n dacc1 se1 s1 r s' Clift Cspec H.
  (* The callback of the handler (2073 to 2085): the flow leaves the
     continuation; the uses; the continuation is not recursive. *)
  unfold trace_exn_handler_callback, handler_cb_text in H. rnorm H.
  unfold papp1 in H. rret H.
  rsub in H as dacc2 v1 R1.
  rsub in H as cue_h v2 R2.
  rret H.
  (* The closure of lines 2353 to 2398. *)
  unfold trace_exn_k, handler_k_text in H. rnorm H.
  rsub in H as p3 v3 R3.
  destruct p3 as [dacc3 consts_h]. rnorm H.
  rsub in H as consts_fork v4 R4.
  rsub in H as cue_far v5 R5.
  rsub in H as dacc4 v6 R6.
  repeat rewrite run_bind_assoc in H.
  rsub in H as handlers v7 R7.
  rret H.
  pose (eh :=
          {| eh_n := n; eh_dacc0 := dacc1; eh_se0 := se1; eh_s0 := s1;
             eh_dacc1 := dacc2; eh_v1 := v1; eh_cue_h := cue_h; eh_v2 := v2;
             eh_dacc2 := dacc3; eh_consts_h := consts_h; eh_v3 := v3;
             eh_consts_fork := consts_fork; eh_v4 := v4;
             eh_cue_far := cue_far; eh_v5 := v5; eh_dacc3 := dacc4;
             eh_v6 := v6; eh_handlers := handlers; eh_v7 := v7 |}).
  assert (Hfrom : end_head_from eh n dacc1 se1 s1).
  { unfold end_head_from. cbn [eh eh_n eh_dacc0 eh_se0 eh_s0].
    repeat split. }
  assert (Hhead : end_head_holds_exn tr ht eh).
  { unfold end_head_holds_exn. cbv zeta.
    cbn [eh eh_n eh_dacc0 eh_se0 eh_s0 eh_dacc1 eh_v1 eh_cue_h eh_v2
      eh_dacc2 eh_consts_h eh_v3 eh_consts_fork eh_v4 eh_cue_far eh_v5
      eh_dacc3 eh_v6 eh_handlers eh_v7].
    repeat split; assumption. }
  (* [after_downwards_traversal_of_body_and_handlers]: its unit of
     fuel is there; the lifted list, which is empty. *)
  cbn [LC.after_downwards_traversal_of_body_and_handlers] in H.
  rsub in H as p8 v8 R8.
  pose proof (Clift eh p8 v8 Hfrom Hhead R8) as Hl.
  destruct p8 as [dacc5 lifted]. cbn [snd] in Hl. subst lifted. rnorm H.
  rret H.
  (* One unit of fuel more: else [down_to_up_for_lifted_continuations]
     is out of fuel, which does not return. At the empty list it
     answers the [down_to_up] that it was given. *)
  revert H. destruct (hp_f4 (ht_prep ht)) as [ | f5] eqn:Ef; intro H.
  { rsub in H as d u Rout.
    cbn [LC.down_to_up_for_lifted_continuations] in Rout.
    exact (False_ind _ (out_of_fuel_does_not_return _ _ _ _ Rout)). }
  cbn [LC.down_to_up_for_lifted_continuations] in H. rret H.
  (* The function that [specialize_continuation_if_needed] is given is
     the closure of lines 1840 to 1918 at the [down_to_up] of the
     outer call, and its data are the data of the head: by
     conversion. *)
  change
    (run
       (LC.specialize_continuation_if_needed (More f5)
          (SimplifyPort.Simplify_expr.simplify_expr f1) dacc5
          (head_data tr ht eh) (end_k_text (en_dtu c)))
       n v8
     = Returned r s')
    in H.
  destruct
    (spec_test_walk f5 (SimplifyPort.Simplify_expr.simplify_expr f1) dacc5
       (head_data tr ht eh) (end_k_text (en_dtu c)) n v8 r s'
       (fun cont handler v9 set u2 u3 uses u4 x u5 Ha Hb Hc Hd He =>
          Cspec eh dacc5 v8 cont handler v9 set u2 u3 uses u4 x u5 Hfrom
            Hhead R8 Ha Hb Hc Hd He)
       H)
    as (single & v9 & v10 & R9 & Htest & Hk).
  destruct (end_k_walk (en_dtu c) dacc5 (head_data tr ht eh) n v10 r s' Hk)
    as (er & Hrest & Hcall).
  (* The third trace, and the call of the [down_to_up]. *)
  exists
    {| et_mid :=
         {| em_head := eh; em_dacc4 := dacc5; em_v8 := v8; em_f5 := f5;
            em_single := single; em_v9 := v9; em_v10 := v10 |};
       et_rest := er |}.
  split; [exact Hfrom | split; [ | exact Hcall]].
  unfold end_trace_holds_exn. cbv zeta.
  cbn [et_mid et_rest em_head em_dacc4 em_v8 em_f5 em_single em_v9 em_v10].
  split; [exact Hhead | split; [ | exact Hrest]].
  unfold end_mid_holds. cbv zeta.
  cbn [em_head em_dacc4 em_v8 em_f5 em_single em_v9 em_v10].
  split; [exact R8 | split; [exact Ef | split; [exact R9 | exact Htest]]].
Qed.
