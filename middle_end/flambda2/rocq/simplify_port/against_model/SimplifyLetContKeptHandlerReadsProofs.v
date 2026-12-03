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

(* CR mshinwell: THE PLACES BELOW WRITE OUT CALLS OF
   Simplify_let_cont_expr.v, OR AN ARGUMENT OF ONE, at the values of a
   trace. The lemma
   [kept_handler_trace_states] repeats, in what it concludes, the
   five equations of [decisions_keep_env]
   (SimplifyLetContKeptHandlerReadsSpec.v, whose file has its own
   CR): five calls of the body of [prepare_dacc_for_handlers] (its
   lines 1959, 2016, 2020, 2021 and 2024 to 2027), in the order of
   that text, with the [Non_recursive] argument of [make_decisions]
   written out as that text builds it. Two assertions of the proof of
   that lemma ([Happ] and [Hnonrec]) write out that argument again:
   the original argument types followed by the lifted-parameter
   argument types (its lines 2016 to 2017), and that list under
   [Non_recursive] (its line 2025). And one step of the proof of
   the theorem (a [destruct]) writes out the declared
   [Flow.Acc.enter_continuation] given the four arguments that
   [simplify_handler] gives it where it enters the continuation (its
   lines 2067 to 2070), run on the flow accumulator of the text of
   the accumulator. That file follows
   middle_end/flambda2/simplify/simplify_let_cont_expr.ml (Git blob
   1e6776fc47b1065bac6f7441cda8d138509731a2), a file under the
   compiler's licence (LGPL-2.1 with the special exception on linking,
   the file LICENSE at the root of this repository). The head above
   is the MIT head of this folder. Which notice should this file
   carry: the donor's head, this one, or both with separately scoped
   notices? *)

(* THE PROOF OF THE STATEMENT OF SimplifyLetContKeptHandlerReadsSpec.v
   ([kept_handler_accumulator_reads]), and one lemma before it.

   THE LEMMA ([kept_handler_trace_states]): the states of a second
   trace on the arm of a handler that is kept, between the declared
   call of the join and the call on the handler. A walk over the
   thirty-five equations of the trace ([head_holds], [mid_holds],
   [prep_holds], [kept_end_holds]), from the state where the trace
   starts: at each equation, the keeping of its call gives that the
   state after has [ok], holds the answer and comes after. The walk
   of the head, the middle and the preparation is that of the other
   arm (SimplifyLetContHandlerStatesProofs.v), step for step; the
   end is of this arm, with the three calls of
   SimplifyLetContToKeptHandlerTraceProofs.v and the assumed keeping
   [lifting_types_keep]. IT IS OF A TRACE GIVEN, NOT OF A RUN OF THE
   TEXT. It also hands on the environment [henv1] that
   [DE.bump_current_level_scope] answered, with the five equations
   of [decisions_keep_env], which [kept_end_holds] has under an
   "exists".

   THE THEOREM. By the condition on the decisions, the environment
   of the trace is [henv1]. The reading of the typing environment
   of the text of the environment that the join answered is carried
   to the state of the first call (the text follows the states; the
   reading of a typing environment held follows them); through the
   two calls on the environment ([de_with_code_age_reads],
   [de_bump_scope_reads], SimplifyLetContHandlerEnvCallsProofs.v,
   with the two claims at the calls of the trace); and to the state
   of the call on the handler. The three calls on the accumulator,
   each as its text read at that state, keep the environment that
   [DA.with_denv] put there. The landed
   [text_env_gives_accumulator] (SimplifyValueTextsStatesProofs.v)
   then gives the reading of the accumulator. From the two calls on
   the environment on, the steps are those of the proof of the other
   arm (SimplifyLetContHandlerReadsProofs.v).

   NO TACTIC IS DEFINED HERE. The walk uses the tactics [held_split],
   [held_solve] and [stays_chain] of SimplifyStatesProofs.v.

   This file follows no file of the compiler beside what the CR
   above says. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlFlambda2Types Require Import FlambdaTypingEnv.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.Simplify_expr SimplifyPort.Simplify_let_cont_expr.
Require SimplifyPort.env.Downwards_acc SimplifyPort.env.Downwards_env.
From SimplifyPort.decl Require Are_lifting_conts Apply_cont_rewrite_id
  Bound_parameters Continuation Continuation_extra_params_and_args
  Continuation_uses Continuation_uses_env Downwards_acc Downwards_env Flambda
  Flambda2_types Flow Join_points Lifted_constant_state Lifted_cont_params
  List Non_recursive_handler One_continuation_use Original_handlers
  Replay_history Scope Simplified_expr Simplify_common
  Unbox_continuation_params.
From SimplifyPortAgainstModel Require Import SimplifyReadingsSpec
  SimplifyExprContractsSpec SimplifyExprReadingsSpec SimplifyBindingSpec
  SimplifyExprStateLawsSpec SimplifyJoinUseEnvTextsSpec
  SimplifyJoinUseEnvTextsProofs SimplifyValueTextsStatesSpec
  SimplifyValueTextsStatesProofs.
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
  SimplifyLetContToKeptHandlerTraceSpec SimplifyLetContToKeptHandlerTraceProofs
  SimplifyLetContHandlerEnvCallsSpec SimplifyLetContHandlerEnvCallsProofs
  SimplifyLetContHandlerReadsSpec SimplifyLetContKeptHandlerReadsSpec.
Import ListNotations.

Local Abbreviation Tyt := SimplifyPort.decl.Flambda2_types.t.
Local Abbreviation ATt :=
  SimplifyPort.decl.Continuation_uses.arg_types_by_use_id.

(* ======================================================================== *)
(* 1. The states of a second trace on the arm of a handler that is kept     *)
(* ======================================================================== *)

(* OF A SECOND TRACE ON THIS ARM, after a first trace whose end holds
   what [trace_end_held] says: the states between the declared call
   of the join and the call on the handler have [ok], hold what the
   calls there are given and come one after the other; and THE FIVE
   EQUATIONS OF [decisions_keep_env] HOLD of an environment [henv1],
   which the state after [DE.bump_current_level_scope] holds. *)
Lemma kept_handler_trace_states (starts : run_start -> Prop) (c : lc_call)
    (tr : body_trace) (ht : handler_trace) :
  let St := record_states starts in
  let pp := ht_prep ht in
  let md := hp_mid pp in
  let n := hh_n (hm_head md) in
  trace_end_held St c tr ->
  enter_flow_keeps St ->
  lifting_fold_keeps St ->
  lifting_types_keep St ->
  kept_handler_trace_holds St tr ht ->
  ok St (ht_u19 ht)
  /\ held St (ht_u19 ht) (JPd.handler_env (ht_join ht))
  /\ stays St (ht_u19 ht) (ht_u21 ht)
  /\ ok St (ht_u21 ht)
  /\ held St (ht_u21 ht) (ht_car ht, JPd.handler_env (ht_join ht))
  /\ ok St (ht_u22 ht)
  /\ held St (ht_u22 ht) (ht_henv0 ht)
  /\ exists (henv1 : DEd.t) (lt : ATt) (tenv_h : TEd.t) (ptypes : list Tyt)
       (uc : ocaml_state),
       run (DEd.bump_current_level_scope (ht_henv0 ht)) n (ht_u22 ht)
       = Returned henv1 (ht_u23 ht)
       /\ run (LC.arg_types_by_use_id_for_lifting LCPd.empty (hm_use_list md))
            n (ht_u23 ht)
          = Returned lt (ht_u24 ht)
       /\ run (DEd.typing_env henv1) n (ht_u24 ht)
          = Returned tenv_h (ht_u25 ht)
       /\ run (TEd.find_params tenv_h (hp_params_incl pp)) n (ht_u25 ht)
          = Returned ptypes uc
       /\ run
            (UCP.make_decisions (UCP.Non_recursive (hm_arg_types md ++ lt))
               henv1 (hp_params_incl pp) ptypes)
            n uc
          = Returned (ht_henv ht, ht_decisions ht) (ht_u26 ht)
       /\ ok St (ht_u23 ht)
       /\ held St (ht_u23 ht) henv1
       /\ stays St (ht_u23 ht) (ht_u34 ht).
Proof.
  intros St pp md n Hend Kflow Kfold Ktypes Hht. subst pp md n.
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
  (* The end on this arm: seventeen computations. *)
  unfold kept_end_holds in Heh. cbv zeta in Heh.
  destruct Heh
    as (henv1 & lt & tenv_h & ptypes & uc & R19 & _ & R20 & R21 & R22 & R23
        & R24 & R25 & Rc & R26 & R27 & R28 & R29 & R30 & R31 & R32 & R33
        & R34).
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
  (* The types of the arguments that the lifting adds, whole. *)
  destruct
    (Ktypes LCPd.empty (hm_use_list (hp_mid (ht_prep ht))) _ (ht_u23 ht) lt
       (ht_u24 ht) Hok23 ltac:(held_solve L) R24)
    as (Hok24 & Hh24 & ? & ?).
  assert
    (Hats : held St (ht_u24 ht) (hm_arg_types (hp_mid (ht_prep ht))))
    by held_solve L.
  assert
    (Happ : held St (ht_u24 ht) (hm_arg_types (hp_mid (ht_prep ht)) ++ lt)).
  { exact (held_app_at St
             (dcode_of
                (SimplifyPort.decl.Apply_cont_rewrite_id.Map.t
                   CUd.arg_at_use))
             (ht_u24 ht) _ lt Hats Hh24). }
  assert
    (Hnonrec :
      held St (ht_u24 ht)
        (UCP.Non_recursive (hm_arg_types (hp_mid (ht_prep ht)) ++ lt))).
  { exact (held_of_ret_call list_of_record (simplify_start starts)
             (simplify_seed starts) (dcode_of CUd.arg_types_by_use_id)
             (dcode_of UCP.continuation_arg_types) UCP.Non_recursive _
             (ht_u24 ht)
             ltac:(in_values values_Unbox_continuation_params) Hok24 Happ). }
  pose proof (run_keeps _ _ _ _ _ _ _ R25 (k_de_typing_env starts _)) as F25.
  specialize (F25 Hok24 ltac:(held_solve L)).
  destruct F25 as (? & ? & ? & ?).
  pose proof (run_keeps _ _ _ _ _ _ _ Rc (k_find_params starts _ _)) as Fc.
  specialize (Fc ltac:(assumption) ltac:(held_solve L)).
  destruct Fc as (? & ? & ? & ?).
  pose proof (run_keeps _ _ _ _ _ _ _ R26 (k_make_decisions starts _ _ _ _))
    as F26.
  specialize (F26 ltac:(assumption) ltac:(held_solve L)).
  destruct F26 as (? & ? & ? & ?).
  held_split L.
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
  (* [held_split] took the pair apart: it is put together again. *)
  assert
    (Hh21 :
      held St (ht_u21 ht) (ht_car ht, JPd.handler_env (ht_join ht)))
    by held_solve L.
  split; [exact Hok19 | ]. split; [exact Hhenv | ].
  split; [exact Hst1921 | ]. split; [exact Hok21 | ].
  split; [exact Hh21 | ]. split; [exact Hok22 | ]. split; [exact Hh22 | ].
  exists henv1, lt, tenv_h, ptypes, uc.
  split; [exact R23 | ]. split; [exact R24 | ]. split; [exact R25 | ].
  split; [exact Rc | ]. split; [exact R26 | ].
  split; [exact Hok23 | ]. split; [exact Hh23 | exact Hst2334].
Qed.

(* ======================================================================== *)
(* 2. The accumulator of the call on the handler                            *)
(* ======================================================================== *)

Theorem kept_handler_accumulator_reads : kept_handler_accumulator_reads_statement.
Proof.
  intros starts Rs Xs Us Ws c tr ht St L TF TH Hdenv Hdacc Hvt Kflow Kfold
    Ktypes Hclaims Hend Hht Hkeep target Hread.
  destruct (kept_handler_trace_states starts c tr ht Hend Kflow Kfold Ktypes
              Hht)
    as (Hok19 & Hh19 & Hst1921 & Hok21 & Hh21 & Hok22 & Hh22 & henv1 & lt
        & tenv_h & ptypes & uc & R23 & R24 & R25 & Rc & R26 & Hok23 & Hh23
        & Hst2334).
  (* THE CONDITION ON THE DECISIONS: the environment of the trace is the
     one that [DE.bump_current_level_scope] answered. *)
  pose proof (Hkeep henv1 lt tenv_h ptypes uc R23 R24 R25 Rc R26) as Ehenv.
  destruct (Hclaims tr ht Hht) as [Hc1 Hc2]. cbv zeta in Hc1, Hc2.
  pose proof Hht as (_ & _ & _ & _ & Heh).
  unfold kept_end_holds in Heh. cbv zeta in Heh.
  destruct Heh
    as (_ & _ & _ & _ & _ & _ & _ & _ & _ & R22 & _ & _ & _ & _ & _ & R27 & _
        & _ & _ & _ & R32 & _ & R34).
  (* From the state after the join to the call on the relation. *)
  assert
    (E21 :
      port_de_te Xs (ht_u21 ht) (JPd.handler_env (ht_join ht))
      = port_de_te Xs (ht_u19 ht) (JPd.handler_env (ht_join ht))).
  { unfold port_de_te, denv_typing_env.
    rewrite (de_text_follows _ _ _ _ L (ht_u19 ht) (ht_u21 ht) _ Hst1921
               Hh19).
    reflexivity. }
  assert
    (Hread21 :
      env_reads (Rs (ht_u21 ht))
        (port_de_te Xs (ht_u21 ht) (JPd.handler_env (ht_join ht))) target).
  { rewrite E21.
    exact
      (proj2
         (te_env_follows _ _ TF (ht_u19 ht) (ht_u21 ht) _ target Hst1921
            (TH (ht_u19 ht) _ Hok19 Hh19))
         Hread). }
  (* The two calls on the environment. *)
  pose proof
    (de_with_code_age_reads starts Rs Xs Us Ws L Hdenv (ht_car ht)
       (JPd.handler_env (ht_join ht)) (ht_henv0 ht) _ (ht_u21 ht) (ht_u22 ht)
       Hok21 Hh21 R22 Hc1 target Hread21)
    as Hread22.
  pose proof
    (de_bump_scope_reads starts Rs Xs Us Ws L Hdenv (ht_henv0 ht) henv1 _
       (ht_u22 ht) (ht_u23 ht) Hok22 Hh22 R23 Hc2 target Hread22)
    as Hread23.
  (* To the state of the call on the handler; and the environment of
     the trace is that one. *)
  assert
    (E34 :
      port_de_te Xs (ht_u34 ht) henv1 = port_de_te Xs (ht_u23 ht) henv1).
  { unfold port_de_te, denv_typing_env.
    rewrite (de_text_follows _ _ _ _ L (ht_u23 ht) (ht_u34 ht) _ Hst2334
               Hh23).
    reflexivity. }
  assert
    (Hread34 :
      env_reads (Rs (ht_u34 ht)) (port_de_te Xs (ht_u34 ht) (ht_henv ht))
        target).
  { rewrite Ehenv. rewrite E34.
    exact
      (proj2
         (te_env_follows _ _ TF (ht_u23 ht) (ht_u34 ht) _ target Hst2334
            (TH (ht_u23 ht) _ Hok23 Hh23))
         Hread23). }
  (* The three calls on the accumulator, each as its text, read at the
     state of the call on the handler. *)
  pose proof
    (text_of_returned _ _ _ _ _ _ _
       (text_da_with_denv_at Xs Hdacc (ht_u34 ht) _ _ _ _) R27)
    as T27.
  unfold DAt.with_denv in T27. rewrite run_ret in T27.
  injection T27 as T27 _.
  pose proof
    (text_of_returned _ _ _ _ _ _ _
       (text_da_with_continuation_uses_env Xs Hdacc (ht_u34 ht) _ _ _ _)
       R32)
    as T32.
  unfold DAt.with_continuation_uses_env in T32. rewrite run_ret in T32.
  injection T32 as T32 _.
  pose proof
    (text_of_returned _ _ _ _ _ _ _
       (text_da_enter_flow Xs Hdacc (ht_u34 ht) _ _ _ _ _ _ _) R34)
    as T34.
  unfold DAt.map_flow_acc in T34. rewrite run_bind in T34.
  destruct
    (run
       (FAd.enter_continuation (th_cont (bt_head tr)) false false
          (ht_all_params ht)
          (DAt.flow_acc (da_text (Xs (ht_u34 ht)) (ht_dacc5 ht))))
       (hh_n (hm_head (hp_mid (ht_prep ht)))) (ht_u33 ht))
    as [fa s1 | e s1 | ]; [ | discriminate T34 | discriminate T34 ].
  rewrite run_ret in T34. injection T34 as T34 _.
  apply (text_env_gives_accumulator (Rs (ht_u34 ht)) (Xs (ht_u34 ht))
           (Hvt (ht_u34 ht)) (ht_dacc_h ht) target).
  unfold accumulator_typing_env.
  rewrite <- T34. cbn [DAt.update_flow_acc DAt.denv].
  rewrite <- T32. cbn [DAt.update_continuation_uses_env DAt.denv].
  rewrite <- T27. cbn [DAt.update_denv DAt.denv].
  exact Hread34.
Qed.
