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

(* THE PROOF OF THE STATEMENT OF SimplifyLetContHandlerStatesSpec.v
   ([handler_trace_states]): a walk over the thirty-four equations
   of a second trace ([head_holds], [mid_holds], [prep_holds],
   [end_holds]), from the state where the trace starts. At each
   equation, the keeping of its call ([run_keeps] of
   SimplifyLetContToBodyTraceProofs.v, with the lemmas of the calls
   of that file and of SimplifyLetContToHandlerTraceProofs.v; the
   three sub-texts taken whole and the entering of the flow by their
   lemmas and the assumed keepings) gives that the state after has
   [ok], holds the answer and comes after. The environment that the
   join answered is held as a part of its answer
   ([held_of_ret_call]).

   NO TACTIC IS DEFINED HERE. The walk uses the tactics [held_split],
   [held_solve] and [stays_chain] of SimplifyStatesProofs.v.

   This file follows no file of the compiler. *)

From Stdlib Require Import ZArith List Bool.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.Simplify_expr SimplifyPort.Simplify_let_cont_expr.
From SimplifyPort.decl Require Are_lifting_conts Bound_parameters
  Continuation Continuation_extra_params_and_args Continuation_uses
  Continuation_uses_env Downwards_acc Downwards_env Flambda Flambda2_types
  Flow Join_points Lifted_constant_state Lifted_cont_params List
  Non_recursive_handler One_continuation_use Original_handlers
  Replay_history Scope Simplified_expr Simplify_common
  Unbox_continuation_params.
From SimplifyPortAgainstModel Require Import
  SimplifyLetContToBodyTraceSpec.
From SimplifyPortAgainstModel Require Import SimplifyCodesSpec
  SimplifyCodesDecl SimplifyStatesSpec SimplifyStatesProofs
  SimplifyReachedSpec SimplifyReachedProofs SimplifyDeclCallsSpec
  SimplifyTextCallsSpec SimplifyCallSites SimplifyListTactics
  SimplifyHeldLawsSpec SimplifyHeldLawsProofs.
From SimplifyPortAgainstModel Require Import
  SimplifyLetContToBodyTraceProofs SimplifyLetContToHandlerTextCopy
  SimplifyLetContToHandlerTraceSpec SimplifyLetContToHandlerTraceProofs
  SimplifyLetContHandlerStatesSpec.
Import ListNotations.

Theorem handler_trace_states : handler_trace_states_statement.
Proof.
  intros starts c tr ht St Hend Kflow Kfold Hht.
  pose proof (reached_stays_laws list_of_record (simplify_start starts)
                (simplify_seed starts)) as L.
  destruct Hend as (Hok26 & Hst26 & Hh26a & Hh26b).
  destruct Hht as (Hhs & Hhh & Hmh & Hph & Heh).
  destruct Hhs as (Hok0 & Hst0 & Hheld0).
  pose proof (reached_grows_of_stays list_of_record (simplify_start starts)
                (simplify_seed starts) (bt_t26 tr) _ Hok26 Hst0)
    as Hg0.
  held_split L.
  (* Three declared constants. *)
  assert (Hemp : held St (hh_s0 (hm_head (hp_mid (ht_prep ht)))) LCPd.empty)
    by (apply (k_empty_held starts); assumption).
  assert (Hbpe : held St (hh_s0 (hm_head (hp_mid (ht_prep ht)))) BPd.empty)
    by (apply (k_bp_empty_held starts); assumption).
  assert
    (Hinl :
      held St (hh_s0 (hm_head (hp_mid (ht_prep ht))))
        ALC.In_inlinable_continuation)
    by (apply (k_inlinable_held starts); assumption).
  (* The head: four computations. *)
  unfold head_holds in Hhh. cbv zeta in Hhh.
  destruct Hhh as (R1 & _ & R2 & R3 & R4).
  pose proof (run_keeps _ _ _ _ _ _ _ R1 (k_are_lifting starts _)) as F1.
  specialize (F1 ltac:(assumption) ltac:(held_solve L)).
  destruct F1 as (? & ? & ? & ?).
  pose proof (run_keeps _ _ _ _ _ _ _ R2 (k_get_and_clear starts _)) as F2.
  specialize (F2 ltac:(assumption) ltac:(held_solve L)).
  destruct F2 as (? & ? & ? & ?).
  held_split L.
  pose proof (run_keeps _ _ _ _ _ _ _ R3 (k_cue starts _)) as F3.
  specialize (F3 ltac:(assumption) ltac:(held_solve L)).
  destruct F3 as (? & ? & ? & ?).
  pose proof (run_keeps _ _ _ _ _ _ _ R4 (k_are_lifting starts _)) as F4.
  specialize (F4 ltac:(assumption) ltac:(held_solve L)).
  destruct F4 as (? & ? & ? & ?).
  (* The middle: nine computations. *)
  unfold mid_holds in Hmh. cbv zeta in Hmh.
  destruct Hmh as (R5 & R6 & R7 & R8 & R9 & R10 & R11 & R12 & R13).
  pose proof (run_keeps _ _ _ _ _ _ _ R5 (k_get_cont_uses starts _ _))
    as F5.
  specialize (F5 ltac:(assumption) ltac:(held_solve L)).
  destruct F5 as (? & Hsu & ? & ?).
  assert
    (Huses :
      held St (hm_u5 (hp_mid (ht_prep ht))) (hm_uses (hp_mid (ht_prep ht)))).
  { exact (proj1 (held_some_at St (dcode_of CUd.t) _ _) Hsu). }
  pose proof (run_keeps _ _ _ _ _ _ _ R6 (k_think starts _ _ _)) as F6.
  specialize (F6 ltac:(assumption) ltac:(held_solve L)).
  destruct F6 as (? & ? & ? & ?).
  pose proof (run_keeps _ _ _ _ _ _ _ R7 (k_with_alc starts _ _)) as F7.
  specialize (F7 ltac:(assumption) ltac:(held_solve L)).
  destruct F7 as (? & ? & ? & ?).
  pose proof
    (fun Hk Hd Hc Hu =>
       at_unit_toplevel_text_kept starts _ _ _ _ _ _ _ _ Hk Hd Hc Hu R8)
    as F8.
  specialize
    (F8 ltac:(assumption) ltac:(held_solve L) ltac:(held_solve L)
       ltac:(held_solve L)).
  destruct F8 as (? & ? & ?).
  pose proof (run_keeps _ _ _ _ _ _ _ R9 (k_set_toplevel starts _ _)) as F9.
  specialize (F9 ltac:(assumption) ltac:(held_solve L)).
  destruct F9 as (? & ? & ? & ?).
  pose proof
    (fun Hk Hd => mark_cold_text_kept starts _ _ _ _ _ _ Hk Hd R10) as F10.
  specialize (F10 ltac:(assumption) ltac:(held_solve L)).
  destruct F10 as (? & ? & ? & ?).
  pose proof (run_keeps _ _ _ _ _ _ _ R11 (k_de_is_cold starts _)) as F11.
  specialize (F11 ltac:(assumption) ltac:(held_solve L)).
  destruct F11 as (? & ? & ? & ?).
  pose proof (run_keeps _ _ _ _ _ _ _ R12 (k_arg_types starts _)) as F12.
  specialize (F12 ltac:(assumption) ltac:(held_solve L)).
  destruct F12 as (? & ? & ? & ?).
  pose proof (run_keeps _ _ _ _ _ _ _ R13 (k_get_uses starts _)) as F13.
  specialize (F13 ltac:(assumption) ltac:(held_solve L)).
  destruct F13 as (? & ? & ? & ?).
  (* The preparation: five computations. *)
  unfold prep_holds in Hph. cbv zeta in Hph.
  destruct Hph as (_ & R14 & R15 & R16 & R17 & R18).
  pose proof (run_keeps _ _ _ _ _ _ _ R14 (k_sort starts _)) as F14.
  specialize (F14 ltac:(assumption) ltac:(held_solve L)).
  destruct F14 as (? & ? & ? & ?).
  pose proof (run_keeps _ _ _ _ _ _ _ R15 (k_enter_handler starts _ _))
    as F15.
  specialize (F15 ltac:(assumption) ltac:(held_solve L)).
  destruct F15 as (? & ? & ? & ?).
  pose proof
    (fun Hk Hl Hu =>
       lifting_text_kept starts _ _ _ _ _ _ Kfold Hk Hl Hu R16)
    as F16.
  specialize
    (F16 ltac:(assumption) ltac:(held_solve L) ltac:(held_solve L)).
  destruct F16 as (? & ? & ? & ?).
  pose proof (run_keeps _ _ _ _ _ _ _ R17 (k_lcp_bound starts _)) as F17.
  specialize (F17 ltac:(assumption) ltac:(held_solve L)).
  destruct F17 as (? & ? & ? & ?).
  pose proof (run_keeps _ _ _ _ _ _ _ R18 (k_append starts _ _)) as F18.
  specialize (F18 ltac:(assumption) ltac:(held_solve L)).
  destruct F18 as (? & ? & ? & ?).
  (* The end: sixteen computations. *)
  unfold end_holds in Heh. cbv zeta in Heh.
  destruct Heh
    as (R19 & _ & R20 & R21 & R22 & R23 & R24 & R25 & R26 & R27 & R28 & R29
        & R30 & R31 & R32 & R33 & R34).
  unfold join_computation in R19.
  pose proof (run_keeps _ _ _ _ _ _ _ R19 (k_join starts _ _ _ _ _)) as F19.
  specialize (F19 ltac:(assumption) ltac:(held_solve L)).
  destruct F19 as (Hok19 & Hjr & ? & ?).
  assert (Hhenv : held St (ht_u19 ht) (JPd.handler_env (ht_join ht))).
  { exact (held_of_ret_call list_of_record (simplify_start starts)
             (simplify_seed starts) (dcode_of JPd.result) (dcode_of DEd.t)
             JPd.handler_env (ht_join ht) (ht_u19 ht)
             ltac:(in_values values_Join_points) Hok19 Hjr). }
  pose proof (run_keeps _ _ _ _ _ _ _ R20 (k_typing_env starts _)) as F20.
  specialize (F20 ltac:(assumption) ltac:(held_solve L)).
  destruct F20 as (? & ? & ? & ?).
  pose proof (run_keeps _ _ _ _ _ _ _ R21 (k_car starts _)) as F21.
  specialize (F21 ltac:(assumption) ltac:(held_solve L)).
  destruct F21 as (Hok21 & ? & ? & ?).
  assert
    (Hh21 :
      held St (ht_u21 ht) (ht_car ht, JPd.handler_env (ht_join ht)))
    by held_solve L.
  assert (Hst1921 : stays St (ht_u19 ht) (ht_u21 ht)) by stays_chain L.
  pose proof (run_keeps _ _ _ _ _ _ _ R22 (k_with_car starts _ _)) as F22.
  specialize (F22 Hok21 Hh21).
  destruct F22 as (Hok22 & Hh22 & ? & ?).
  pose proof (run_keeps _ _ _ _ _ _ _ R23 (k_bump starts _)) as F23.
  specialize (F23 Hok22 Hh22).
  destruct F23 as (Hok23 & Hh23 & ? & ?).
  pose proof (run_keeps _ _ _ _ _ _ _ R24 (k_no_lifting starts _)) as F24.
  specialize (F24 ltac:(assumption) ltac:(held_solve L)).
  destruct F24 as (? & ? & ? & ?).
  pose proof (run_keeps _ _ _ _ _ _ _ R25 (k_with_alc starts _ _)) as F25.
  specialize (F25 ltac:(assumption) ltac:(held_solve L)).
  destruct F25 as (? & ? & ? & ?).
  pose proof (run_keeps _ _ _ _ _ _ _ R26 (k_do_not_unbox starts _)) as F26.
  specialize (F26 ltac:(assumption) ltac:(held_solve L)).
  destruct F26 as (? & ? & ? & ?).
  pose proof (run_keeps _ _ _ _ _ _ _ R27 (k_with_denv starts _ _)) as F27.
  specialize (F27 ltac:(assumption) ltac:(held_solve L)).
  destruct F27 as (? & ? & ? & ?).
  pose proof (run_keeps _ _ _ _ _ _ _ R28 (k_typing_env starts _)) as F28.
  specialize (F28 ltac:(assumption) ltac:(held_solve L)).
  destruct F28 as (? & ? & ? & ?).
  pose proof (run_keeps _ _ _ _ _ _ _ R29 (k_notify starts _ _)) as F29.
  specialize (F29 ltac:(assumption) ltac:(held_solve L)).
  destruct F29 as (? & ? & ? & ?).
  pose proof (run_keeps _ _ _ _ _ _ _ R30 (k_cue starts _)) as F30.
  specialize (F30 ltac:(assumption) ltac:(held_solve L)).
  destruct F30 as (? & ? & ? & ?).
  pose proof (run_keeps _ _ _ _ _ _ _ R31 (k_reset starts _)) as F31.
  specialize (F31 ltac:(assumption) ltac:(held_solve L)).
  destruct F31 as (? & ? & ? & ?).
  pose proof (run_keeps _ _ _ _ _ _ _ R32 (k_with_cue starts _ _)) as F32.
  specialize (F32 ltac:(assumption) ltac:(held_solve L)).
  destruct F32 as (? & ? & ? & ?).
  pose proof (run_keeps _ _ _ _ _ _ _ R33 (k_append starts _ _)) as F33.
  specialize (F33 ltac:(assumption) ltac:(held_solve L)).
  destruct F33 as (? & ? & ? & ?).
  pose proof (fun Hk Hh => Kflow _ _ _ _ _ _ _ _ _ Hk Hh R34) as F34.
  specialize (F34 ltac:(assumption) ltac:(held_solve L)).
  destruct F34 as (? & ? & ? & ?).
  assert (Hst2334 : stays St (ht_u23 ht) (ht_u34 ht)) by stays_chain L.
  unfold handler_mid_held.
  exact
    (conj Hok19
       (conj Hhenv
          (conj Hst1921
             (conj Hok21
                (conj Hh21
                   (conj Hok22
                      (conj Hh22 (conj Hok23 (conj Hh23 Hst2334))))))))).
Qed.
