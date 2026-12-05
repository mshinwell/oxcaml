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

(* CR mshinwell: the definitions [kept_exn_end_holds] and
   [kept_demoted_end_holds] say calls of the bodies of
   [prepare_dacc_for_handlers] and [simplify_handler] of
   Simplify_let_cont_expr.v (which begin at its lines 1921 and 2049)
   in the order of that text, each applied to fields of the record of
   the second trace or to a value that the definition names; and
   [trace_exn_k] applies the closure of its lines 2353 to 2398 (the
   copy of SimplifyLetContToHandlerTextCopy.v) to such fields. ONE
   ARGUMENT IS WRITTEN OUT AS THAT TEXT BUILDS IT: on the demoted arm,
   the [Non_recursive] argument of [make_decisions], the original
   argument types followed by the lifted-parameter argument types
   (its lines 2016 to 2017 and 2024 to 2025). That file follows
   middle_end/flambda2/simplify/simplify_let_cont_expr.ml (Git blob
   1e6776fc47b1065bac6f7441cda8d138509731a2), a file under the
   compiler's licence (LGPL-2.1 with the special exception on linking,
   the file LICENSE at the root of this repository). The head above
   is the MIT head of this folder. Which notice should this file
   carry: the donor's head, this one, or both with separately scoped
   notices? *)

(* The way down of a [Let_cont] that is not recursive and whose handler is
   an exception handler that is kept, from the callback of the body's call
   to the call of the simplifier on the handler. The definitions follow
   Simplify_let_cont_expr.v of the Rocq text, whose lines they cite; the
   proofs are in SimplifyLetContToKeptExnHandlerTraceProofs.v. README.md
   explains the terms Rocq text of Simplify, fuel, [ok], held and [stays],
   and which join and which meet are meant.

   If the join's answer says that the continuation escapes, the handler stays
   an exception handler; if not, it is demoted (lines 1996 to 2010).
   [to_kept_exn_handler_same_run_statement] is about the first arm and
   [to_kept_demoted_handler_same_run_statement] about the second. Each assumes
   a first trace (SimplifyLetContToBodyTraceSpec.v), a record of the answers
   and states of the calls up to the body's call, and that the body's callback
   is called from a state with [ok], after the end of that trace, that holds
   its arguments. If the callback returns at a fuel, there is a second trace
   on the arm, and the call on the handler, with the text's closure as
   callback, returns the same answer at the same state and fuel.

   They also assume that the handler is an exception handler, the conditions
   [not_lifting_at], [uses_recorded_at], [sort_normal_at],
   [not_single_inlinable_at], and [escapes_at] or [not_escapes_at] on what
   declared calls of the run answer where they return, two claims about
   declared constructors, and two keepings ([returns_keep]: a computation
   keeps the states where it returns); the demoted arm adds
   [lifting_types_keep]. *)

From Stdlib Require Import ZArith List.
From Simplify Require Import Port_monad Kit_laws.
Require Simplify.Simplify_expr Simplify.Simplify_let_cont_expr.
From Simplify.decl Require Are_lifting_conts Bound_parameters
  Continuation Continuation_extra_params_and_args Continuation_uses
  Continuation_uses_env Downwards_acc Downwards_env Flambda Flambda2_types
  Flow Join_points Lifted_constant_state Lifted_cont_params List
  Non_recursive_handler One_continuation_use Original_handlers
  Simplified_expr Simplify_common Unbox_continuation_params.
From SimplifyAgainstModel Require Import
  SimplifyLetContToBodyTraceSpec SimplifyLetContToHandlerTextCopy
  SimplifyLetContToHandlerTraceSpec SimplifyLetContToKeptHandlerTraceSpec.
(* The names of the states are imported last. *)
From SimplifyAgainstModel Require Import SimplifyStatesSpec
  SimplifyCodesDecl SimplifyReachedSpec SimplifyTextCallsSpec.
Import ListNotations.

Local Abbreviation DAt := Simplify.decl.Downwards_acc.t.
Local Abbreviation DEt := Simplify.decl.Downwards_env.t.
Local Abbreviation SEt := Simplify.decl.Simplified_expr.t.
Local Abbreviation CUEt := Simplify.decl.Continuation_uses_env.t.
Local Abbreviation ATt :=
  Simplify.decl.Continuation_uses.arg_types_by_use_id.
Local Abbreviation JRt := Simplify.decl.Join_points.result.
Local Abbreviation TEt := Simplify.decl.Flambda2_types.Typing_env.t.
Local Abbreviation dtu_type :=
  (Simplify.decl.Simplify_common.down_to_up SEt).
Local Abbreviation k_type := (DAt -> SEt -> CUEt -> M (SEt * DAt)).

Local Abbreviation Tyt := Simplify.decl.Flambda2_types.t.

(* ======================================================================== *)
(* 1. The second trace where the handler stays an exception handler         *)
(* ======================================================================== *)

(* The end of a second trace where the handler stays an exception handler.
   The join's answer says that the continuation escapes and does not say
   "a single inlinable use"; the unboxing decisions are those of the
   declared [Unbox_continuation_params.make_do_not_unbox_decisions], and
   the continuation enters the flow accumulator as an exception handler. *)
Definition kept_exn_end_holds (tr : body_trace) (ht : handler_trace) : Prop :=
  let h1 := bt_head tr in
  let pp := ht_prep ht in
  let md := hp_mid pp in
  let hd := hm_head md in
  let n := hh_n hd in
  (* 1946, 1947 *)
  run (join_computation tr pp) n (hp_u18 pp)
  = Returned (ht_join ht) (ht_u19 ht)
  /\ JPd.is_single_inlinable_use (ht_join ht) = false
  (* 2000 *)
  /\ JPd.escapes (ht_join ht) = true
  (* 1950 *)
  /\ run (DAd.typing_env (hm_dacc2 md)) n (ht_u19 ht)
     = Returned (ht_tenv ht) (ht_u20 ht)
  (* 1951 *)
  /\ run (TEd.code_age_relation (ht_tenv ht)) n (ht_u20 ht)
     = Returned (ht_car ht) (ht_u21 ht)
  (* 1955 to 1958 *)
  /\ run
       (DEd.with_code_age_relation (ht_car ht)
          (JPd.handler_env (ht_join ht)))
       n (ht_u21 ht)
     = Returned (ht_henv0 ht) (ht_u22 ht)
  (* 1959 *)
  /\ run (DEd.bump_current_level_scope (ht_henv0 ht)) n (ht_u22 ht)
     = Returned (ht_henv ht) (ht_u23 ht)
  (* 2009, with 1961 to 1965 *)
  /\ run (UCP.make_do_not_unbox_decisions (hp_params_incl pp)) n (ht_u23 ht)
     = Returned (ht_decisions ht) (ht_u26 ht)
  (* 2043 *)
  /\ run (DAd.with_denv (hm_dacc2 md) (ht_henv ht)) n (ht_u26 ht)
     = Returned (ht_dacc4 ht) (ht_u27 ht)
  (* 2057 *)
  /\ run (DAd.typing_env (ht_dacc4 ht)) n (ht_u27 ht)
     = Returned (ht_tenv2 ht) (ht_u28 ht)
  (* 2058 *)
  /\ run (TEd.notify_test_observer (ht_tenv2 ht) (th_cont h1)) n (ht_u28 ht)
     = Returned tt (ht_u29 ht)
  (* 2060 *)
  /\ run (DAd.continuation_uses_env (ht_dacc4 ht)) n (ht_u29 ht)
     = Returned (ht_cue4 ht) (ht_u30 ht)
  (* 2061 *)
  /\ run (CUEd.reset_uses (ht_cue4 ht)) n (ht_u30 ht)
     = Returned (ht_cue_reset ht) (ht_u31 ht)
  (* 2062 *)
  /\ run (DAd.with_continuation_uses_env (ht_dacc4 ht) (ht_cue_reset ht)) n
       (ht_u31 ht)
     = Returned (ht_dacc5 ht) (ht_u32 ht)
  (* 2065 *)
  /\ run (BPd.append BPd.empty (th_params h1)) n (ht_u32 ht)
     = Returned (ht_all_params ht) (ht_u33 ht)
  (* 2067 to 2070 *)
  /\ run
       (enter_flow_text (ht_dacc5 ht) (th_cont h1) false true
          (ht_all_params ht))
       n (ht_u33 ht)
     = Returned (ht_dacc_h ht) (ht_u34 ht).

(* The whole second trace on that arm, after the first trace [tr], is
   [head_start], [head_holds], [mid_holds] and [prep_holds] of
   SimplifyLetContToHandlerTraceSpec.v, followed by the end above. *)
Definition kept_exn_handler_trace_holds (St : states) (tr : body_trace)
    (ht : handler_trace) : Prop :=
  let pp := ht_prep ht in
  let md := hp_mid pp in
  let hd := hm_head md in
  head_start St tr hd
  /\ head_holds hd
  /\ mid_holds tr md
  /\ prep_holds tr pp
  /\ kept_exn_end_holds tr ht.

(* These are [trace_k], [trace_handler_callback] and [trace_handler_call]
   of SimplifyLetContToHandlerTraceSpec.v with the exception-handler flag
   of the closure of lines 2353 to 2398 (line 2368) set to [true]. The
   [false] given to [handler_cb_text] means "not recursive". *)
Definition trace_exn_k (c : lc_call) (f1 : fuel) (tr : body_trace)
    (ht : handler_trace) : k_type :=
  let h1 := bt_head tr in
  let pp := ht_prep ht in
  let md := hp_mid pp in
  let hd := hm_head md in
  handler_k_text (More (hp_f4 pp))
    (Simplify.Simplify_expr.simplify_expr f1)
    (en_dtu c) (th_denv_join h1) (trace_data tr) (hh_se0 hd) (hh_dacc1 hd)
    (hh_consts hd) (hh_cue hd) (hh_previous hd) (handler_original h1)
    (th_cont h1) (th_params h1) LCPd.empty (hm_toplevel md) (hm_cold md)
    (ht_decisions ht) true (JPd.extra_params_and_args (ht_join ht)).

Definition trace_exn_handler_callback (c : lc_call) (f1 : fuel)
    (tr : body_trace) (ht : handler_trace) : dtu_type :=
  handler_cb_text (th_cont (bt_head tr)) false (trace_exn_k c f1 tr ht).

Definition trace_exn_handler_call (c : lc_call) (f1 : fuel)
    (tr : body_trace) (ht : handler_trace) : handler_text_call :=
  {| htc_s := ht_u34 ht; htc_dacc := ht_dacc_h ht;
     htc_handler := th_hexpr (bt_head tr);
     htc_cb := trace_exn_handler_callback c f1 tr ht |}.

(* ======================================================================== *)
(* 2. The second trace where the exception handler is demoted               *)
(* ======================================================================== *)

(* The end of a second trace where the exception handler is demoted. The
   join's answer says that the continuation does not escape and does not
   say "a single inlinable use". The declared [DA.demote_exn_handler],
   given the accumulator and the continuation, answers [ht_dacc3]; then
   the text goes on as [kept_end_holds]
   (SimplifyLetContToKeptHandlerTraceSpec.v) does for a handler that is
   not an exception handler. *)
Definition kept_demoted_end_holds (tr : body_trace) (ht : handler_trace)
    : Prop :=
  let h1 := bt_head tr in
  let pp := ht_prep ht in
  let md := hp_mid pp in
  let hd := hm_head md in
  let n := hh_n hd in
  exists (henv1 : DEt) (lt : ATt) (tenv_h : TEt) (ptypes : list Tyt)
    (ud uc : ocaml_state),
    (* 1946, 1947 *)
    run (join_computation tr pp) n (hp_u18 pp)
    = Returned (ht_join ht) (ht_u19 ht)
    /\ JPd.is_single_inlinable_use (ht_join ht) = false
    (* 2000 *)
    /\ JPd.escapes (ht_join ht) = false
    (* 1950 *)
    /\ run (DAd.typing_env (hm_dacc2 md)) n (ht_u19 ht)
       = Returned (ht_tenv ht) (ht_u20 ht)
    (* 1951 *)
    /\ run (TEd.code_age_relation (ht_tenv ht)) n (ht_u20 ht)
       = Returned (ht_car ht) (ht_u21 ht)
    (* 1955 to 1958 *)
    /\ run
         (DEd.with_code_age_relation (ht_car ht)
            (JPd.handler_env (ht_join ht)))
         n (ht_u21 ht)
       = Returned (ht_henv0 ht) (ht_u22 ht)
    (* 1959 *)
    /\ run (DEd.bump_current_level_scope (ht_henv0 ht)) n (ht_u22 ht)
       = Returned henv1 (ht_u23 ht)
    (* 2003 *)
    /\ run (DAd.demote_exn_handler (hm_dacc2 md) (th_cont h1)) n (ht_u23 ht)
       = Returned (ht_dacc3 ht) ud
    (* 2016; the function is at 367 *)
    /\ run (LC.arg_types_by_use_id_for_lifting LCPd.empty (hm_use_list md))
         n ud
       = Returned lt (ht_u24 ht)
    (* 2020 *)
    /\ run (DEd.typing_env henv1) n (ht_u24 ht)
       = Returned tenv_h (ht_u25 ht)
    (* 2021 *)
    /\ run (TEd.find_params tenv_h (hp_params_incl pp)) n (ht_u25 ht)
       = Returned ptypes uc
    (* 2024 to 2027 *)
    /\ run
         (UCP.make_decisions (UCP.Non_recursive (hm_arg_types md ++ lt))
            henv1 (hp_params_incl pp) ptypes)
         n uc
       = Returned (ht_henv ht, ht_decisions ht) (ht_u26 ht)
    (* 2043 *)
    /\ run (DAd.with_denv (ht_dacc3 ht) (ht_henv ht)) n (ht_u26 ht)
       = Returned (ht_dacc4 ht) (ht_u27 ht)
    (* 2057 *)
    /\ run (DAd.typing_env (ht_dacc4 ht)) n (ht_u27 ht)
       = Returned (ht_tenv2 ht) (ht_u28 ht)
    (* 2058 *)
    /\ run (TEd.notify_test_observer (ht_tenv2 ht) (th_cont h1)) n (ht_u28 ht)
       = Returned tt (ht_u29 ht)
    (* 2060 *)
    /\ run (DAd.continuation_uses_env (ht_dacc4 ht)) n (ht_u29 ht)
       = Returned (ht_cue4 ht) (ht_u30 ht)
    (* 2061 *)
    /\ run (CUEd.reset_uses (ht_cue4 ht)) n (ht_u30 ht)
       = Returned (ht_cue_reset ht) (ht_u31 ht)
    (* 2062 *)
    /\ run (DAd.with_continuation_uses_env (ht_dacc4 ht) (ht_cue_reset ht)) n
         (ht_u31 ht)
       = Returned (ht_dacc5 ht) (ht_u32 ht)
    (* 2065 *)
    /\ run (BPd.append BPd.empty (th_params h1)) n (ht_u32 ht)
       = Returned (ht_all_params ht) (ht_u33 ht)
    (* 2067 to 2070 *)
    /\ run
         (enter_flow_text (ht_dacc5 ht) (th_cont h1) false false
            (ht_all_params ht))
         n (ht_u33 ht)
       = Returned (ht_dacc_h ht) (ht_u34 ht).

(* The same as [kept_exn_handler_trace_holds], with the end of the demoted
   arm. *)
Definition kept_demoted_handler_trace_holds (St : states) (tr : body_trace)
    (ht : handler_trace) : Prop :=
  let pp := ht_prep ht in
  let md := hp_mid pp in
  let hd := hm_head md in
  head_start St tr hd
  /\ head_holds hd
  /\ mid_holds tr md
  /\ prep_holds tr pp
  /\ kept_demoted_end_holds tr ht.

(* ======================================================================== *)
(* 3. The conditions                                                        *)
(* ======================================================================== *)

(* [escapes_at] says that, after the five computations of a preparation,
   if the declared call of the join (lines 1946 and 1947) returns, its
   answer says that the continuation escapes; [not_escapes_at] says that
   it does not. They select the branch of line 2000. No statement of this
   folder gives either condition of a run of the compiler. *)
Definition escapes_at (tr : body_trace) (n : nat) (dacc0 : DAt) (se0 : SEt)
    (s0 : ocaml_state) : Prop :=
  forall (pp : handler_prep) (x : JRt) (s' : ocaml_state),
    head_from (hm_head (hp_mid pp)) n dacc0 se0 s0 ->
    head_holds (hm_head (hp_mid pp)) -> mid_holds tr (hp_mid pp) ->
    prep_holds tr pp ->
    run (join_computation tr pp) n (hp_u18 pp) = Returned x s' ->
    JPd.escapes x = true.

Definition not_escapes_at (tr : body_trace) (n : nat) (dacc0 : DAt)
    (se0 : SEt) (s0 : ocaml_state) : Prop :=
  forall (pp : handler_prep) (x : JRt) (s' : ocaml_state),
    head_from (hm_head (hp_mid pp)) n dacc0 se0 s0 ->
    head_holds (hm_head (hp_mid pp)) -> mid_holds tr (hp_mid pp) ->
    prep_holds tr pp ->
    run (join_computation tr pp) n (hp_u18 pp) = Returned x s' ->
    JPd.escapes x = false.

(* ======================================================================== *)
(* 4. The statements                                                        *)
(* ======================================================================== *)

(* This is [to_kept_handler_same_run_statement]
   (SimplifyLetContToKeptHandlerTraceSpec.v) for an exception handler whose
   continuation escapes: it adds [escapes_at], has the trace and the call
   on the handler of this arm, and has no premise [lifting_types_keep],
   since this arm does not call the function that it is about. *)
Definition to_kept_exn_handler_same_run_statement : Prop :=
  forall (starts : run_start -> Prop) (c : lc_call) (f1 : fuel)
    (tr : body_trace) (n : nat) (dacc0 : DAt) (se0 : SEt)
    (s0 : ocaml_state) (r : SEt * DAt) (s' : ocaml_state),
    let St := record_states starts in
    trace_holds St c tr ->
    trace_end_held St c tr ->
    create_answers_record tr ->
    create_non_recursive_answers_constructor tr ->
    enter_flow_keeps St ->
    lifting_fold_keeps St ->
    th_is_exn (bt_head tr) = true ->
    not_lifting_at n dacc0 s0 ->
    uses_recorded_at tr n dacc0 se0 s0 ->
    sort_normal_at tr n dacc0 se0 s0 ->
    not_single_inlinable_at tr n dacc0 se0 s0 ->
    escapes_at tr n dacc0 se0 s0 ->
    ok St s0 ->
    stays St (bt_t26 tr) s0 ->
    held St s0 (dacc0, se0) ->
    run (trace_callback c f1 tr dacc0 se0) n s0 = Returned r s' ->
    exists ht : handler_trace,
      head_from (hm_head (hp_mid (ht_prep ht))) n dacc0 se0 s0
      /\ kept_exn_handler_trace_holds St tr ht
      /\ handler_end_held St tr ht
      /\ run (handler_computation f1 (trace_exn_handler_call c f1 tr ht)) n
           (ht_u34 ht)
         = Returned r s'.

(* The same for a demoted handler: the condition is [not_escapes_at], and
   the call on the handler is [trace_handler_call] of
   SimplifyLetContToHandlerTraceSpec.v at the record of this trace. *)
Definition to_kept_demoted_handler_same_run_statement : Prop :=
  forall (starts : run_start -> Prop) (c : lc_call) (f1 : fuel)
    (tr : body_trace) (n : nat) (dacc0 : DAt) (se0 : SEt)
    (s0 : ocaml_state) (r : SEt * DAt) (s' : ocaml_state),
    let St := record_states starts in
    trace_holds St c tr ->
    trace_end_held St c tr ->
    create_answers_record tr ->
    create_non_recursive_answers_constructor tr ->
    enter_flow_keeps St ->
    lifting_fold_keeps St ->
    lifting_types_keep St ->
    th_is_exn (bt_head tr) = true ->
    not_lifting_at n dacc0 s0 ->
    uses_recorded_at tr n dacc0 se0 s0 ->
    sort_normal_at tr n dacc0 se0 s0 ->
    not_single_inlinable_at tr n dacc0 se0 s0 ->
    not_escapes_at tr n dacc0 se0 s0 ->
    ok St s0 ->
    stays St (bt_t26 tr) s0 ->
    held St s0 (dacc0, se0) ->
    run (trace_callback c f1 tr dacc0 se0) n s0 = Returned r s' ->
    exists ht : handler_trace,
      head_from (hm_head (hp_mid (ht_prep ht))) n dacc0 se0 s0
      /\ kept_demoted_handler_trace_holds St tr ht
      /\ handler_end_held St tr ht
      /\ run (handler_computation f1 (trace_handler_call c f1 tr ht)) n
           (ht_u34 ht)
         = Returned r s'.
