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

(* CR mshinwell: the two records and the two definitions of the trace
   ([trace_head], [body_trace], [trace_to_replay], [trace_from_replay])
   say the calls of the bodies of [simplify_let_cont],
   [split_non_recursive_let_cont] and [simplify_let_cont0] of
   Simplify_let_cont_expr.v (2722 to 2753, 299 to 316, 2542 to 2719)
   in the order of that text, each applied to fields of the records;
   five sub-expressions of that text are written out (section 1). That
   file follows
   middle_end/flambda2/simplify/simplify_let_cont_expr.ml (Git blob
   1e6776fc47b1065bac6f7441cda8d138509731a2), a file under the
   compiler's licence (LGPL-2.1 with the special exception on linking,
   the file LICENSE at the root of this repository). The head above
   is the MIT head of this folder. Which notice should this file
   carry: the donor's head, this one, or both with separately scoped
   notices? *)

(* The theorem here, proved in SimplifyLetContToBodyTraceProofs.v, follows
   the way down of a [Let_cont] that is not recursive, from the text of
   [simplify_let_cont] (lines 2722 to 2753 of Simplify_let_cont_expr.v,
   with [split_non_recursive_let_cont], 299 to 316, and
   [simplify_let_cont0], 2542 to 2719) to its call of the simplifier on the
   body. README.md explains the terms Rocq text of Simplify, declared
   function, fuel, states of record, list of record, [ok], held, [stays]
   and keeps the states.

   [to_body_same_run_statement] is stated at the states of record. If the
   text of [simplify_let_cont] returns at a fuel [n] from a state with [ok]
   that comes after the state of the outer call and holds the accumulator
   and the [Let_cont], then there is a trace at [n] from that state, the
   state where the trace ends satisfies [trace_end_held], and the call of
   the simplifier on the body, run at [n] from that state, returns the same
   answer at the same state.

   A trace records the twenty-six computations of the text on this path, in
   its order, each run at [n] from the state where the one before ended and
   returning what the text binds. Twenty-four are one declared call each;
   two are conditional sub-expressions ([can_be_lifted_text], [seen_text]).
   Each call of the path is in the list of record, so the theorem does
   not assume that any call keeps the states. It assumes [still_recording_from]:
   on this path, [Replay_history.replay_continuation_mapping] answers
   [Still_recording] where it returns. Lines cited are of the same file. *)

From Stdlib Require Import ZArith List.
From Simplify Require Import Port_monad Kit_laws.
Require Simplify.Simplify_expr Simplify.Simplify_let_cont_expr.
From Simplify.decl Require Bound_parameters Continuation
  Continuation_uses_env Downwards_acc Downwards_env Flambda
  Lifted_constant_state Lifted_cont_params Non_recursive_handler
  Num_occurrences Or_unknown Original_handlers Replay_history
  Simplified_expr Simplify_common Specialization_cost.
From SimplifyAgainstModel Require Import SimplifyStatesSpec
  SimplifyCodesDecl SimplifyReachedSpec SimplifyTextCallsSpec.
Import ListNotations.

Local Abbreviation DAt := Simplify.decl.Downwards_acc.t.
Local Abbreviation DEt := Simplify.decl.Downwards_env.t.
Local Abbreviation SEt := Simplify.decl.Simplified_expr.t.
Local Abbreviation Kc := Simplify.decl.Continuation.t.
Local Abbreviation FlE := Simplify.decl.Flambda.Expr.t.
Local Abbreviation BPs := Simplify.decl.Bound_parameters.t.
Local Abbreviation LCSt := Simplify.decl.Lifted_constant_state.t.
Local Abbreviation LCPt := Simplify.decl.Lifted_cont_params.t.
Local Abbreviation NRHt :=
  Simplify.decl.Flambda.Non_recursive_let_cont_handler.t.
Local Abbreviation CHt := Simplify.decl.Flambda.Continuation_handler.t.
Local Abbreviation NRt := Simplify.decl.Non_recursive_handler.t.
Local Abbreviation OHt := Simplify.decl.Original_handlers.t.
Local Abbreviation RHt := Simplify.decl.Replay_history.t.
Local Abbreviation CUEt := Simplify.decl.Continuation_uses_env.t.
Local Abbreviation OCCt :=
  (Simplify.decl.Or_unknown.t Simplify.decl.Num_occurrences.t).
Local Abbreviation dtu_type :=
  (Simplify.decl.Simplify_common.down_to_up SEt).

(* ======================================================================== *)
(* 0. The outer call and the term                                           *)
(* ======================================================================== *)

(* The outer call: the state at which the simplifier was called on the
   term, the accumulator and the [down_to_up] that it was given. *)
Record lc_call : Type := {
  en_s : ocaml_state;
  en_dacc : DAt;
  en_dtu : dtu_type
}.

(* A [Let_cont] that is not recursive, built from its four parts. *)
Definition lc_term (handler : NRHt) (occurrences : OCCt)
    (traps can_be_lifted : bool) : Simplify.decl.Flambda.Let_cont.t :=
  Simplify.decl.Flambda.Non_recursive handler occurrences traps
    can_be_lifted.

(* ======================================================================== *)
(* 1. Five sub-expressions of the text                                      *)
(* ======================================================================== *)

(* The two openings of [split_non_recursive_let_cont] (302 to 304, and 309
   and 310), each with the function that returns what it is given. *)
Definition open_cont_text (handler : NRHt) : M (Kc * FlE) :=
  Simplify.decl.Flambda.Non_recursive_let_cont_handler.pattern_match
    handler (fun cont body => ret (cont, body)).

Definition open_params_text (ch : CHt) : M (BPs * FlE) :=
  Simplify.decl.Flambda.Continuation_handler.pattern_match ch
    (fun params handler => ret (params, handler)).

(* The local [can_be_lifted] of [simplify_let_cont0] (2556 to 2563): the
   second call is made only where the first answers [true]. *)
Definition can_be_lifted_text (handlers : OHt) (denv : DEt) : M bool :=
  let! tmp1 := Simplify.decl.Original_handlers.can_be_lifted handlers in
  and_then tmp1
    (let! tmp2 :=
       Simplify.decl.Downwards_env.has_seen_a_non_liftable_continuation
         denv
     in
     ret (negb tmp2)).

(* The accumulator that records, where [can_be_lifted] is false, that a
   continuation that is not liftable has been seen ([simplify_let_cont0],
   2699 to 2703). *)
Definition seen_text (can_be_lifted : bool) (dacc : DAt) : M DAt :=
  if can_be_lifted
  then ret dacc
  else
    Simplify.decl.Downwards_acc.map_denv dacc
      Simplify.decl.Downwards_env.set_has_seen_a_non_liftable_continuation.

(* One declared call (2580), under a shorter name. *)
Definition variables_defined_text (denv : DEt) : M LCPt :=
  Simplify.decl.Downwards_env.variables_defined_in_current_continuation
    denv.

(* ======================================================================== *)
(* 2. The trace                                                             *)
(* ======================================================================== *)

(* The first part of a trace: the fuel, the [Let_cont], the starting state,
   and the answers and ending states of the first twenty computations. *)
Record trace_head : Type := {
  th_n : nat;
  th_handler : NRHt;
  th_occurrences : OCCt;
  th_traps : bool;
  th_lc_can_be_lifted : bool;
  th_s1 : ocaml_state;
  (* [split_non_recursive_let_cont] *)
  th_cont : Kc;
  th_body : FlE;
  th_t1 : ocaml_state;
  th_ch : CHt;
  th_t2 : ocaml_state;
  th_is_exn : bool;
  th_t3 : ocaml_state;
  th_is_cold : bool;
  th_t4 : ocaml_state;
  th_params : BPs;
  th_hexpr : FlE;
  th_t5 : ocaml_state;
  th_nrh : NRt;
  th_t6 : ocaml_state;
  (* [simplify_let_cont] *)
  th_handlers : OHt;
  th_t7 : ocaml_state;
  (* [simplify_let_cont0] *)
  th_dacc1 : DAt;
  th_prior : LCSt;
  th_t8 : ocaml_state;
  th_denv0 : DEt;
  th_t9 : ocaml_state;
  th_can_be_lifted : bool;
  th_t10 : ocaml_state;
  th_denv_join : DEt;
  th_t11 : ocaml_state;
  th_denv_body0 : DEt;
  th_t12 : ocaml_state;
  th_vars : LCPt;
  th_t13 : ocaml_state;
  th_cost : int;
  th_t14 : ocaml_state;
  th_bound : list Kc;
  th_t15 : ocaml_state;
  th_denv_defined : DEt;
  th_t16 : ocaml_state;
  th_denv_cost : DEt;
  th_t17 : ocaml_state;
  th_cbl_again : bool;
  th_t18 : ocaml_state;
  th_denv_body : DEt;
  th_t19 : ocaml_state;
  th_replay : RHt;
  th_t20 : ocaml_state
}.

(* The whole trace: its first part, then what the six later computations
   answered and where each ended. *)
Record body_trace : Type := {
  bt_head : trace_head;
  bt_t21 : ocaml_state;
  bt_dacc2 : DAt;
  bt_t22 : ocaml_state;
  bt_dacc3 : DAt;
  bt_t23 : ocaml_state;
  bt_cue : CUEt;
  bt_t24 : ocaml_state;
  bt_cue_arity : CUEt;
  bt_t25 : ocaml_state;
  bt_dacc_body : DAt;
  bt_t26 : ocaml_state
}.

(* The [Let_cont] of a trace. *)
Definition th_let_cont (h : trace_head)
    : Simplify.decl.Flambda.Let_cont.t :=
  lc_term (th_handler h) (th_occurrences h) (th_traps h)
    (th_lc_can_be_lifted h).

(* Where a trace starts: a state with [ok] that comes after the state of the
   outer call and holds the accumulator of that call and the [Let_cont]. *)
Definition trace_start (St : states) (c : lc_call) (h : trace_head)
    : Prop :=
  ok St (th_s1 h)
  /\ stays St (en_s c) (th_s1 h)
  /\ held St (th_s1 h) (en_dacc c, th_let_cont h).

(* The trace up to the replay history: twenty computations, each run at the
   fuel of the trace from the state where the one before ended, and each
   returning what the text binds. *)
Definition trace_to_replay (c : lc_call) (h : trace_head) : Prop :=
  let n := th_n h in
  (* 302 to 304 *)
  run (open_cont_text (th_handler h)) n (th_s1 h)
  = Returned (th_cont h, th_body h) (th_t1 h)
  (* 306 *)
  /\ run
       (Simplify.decl.Flambda.Non_recursive_let_cont_handler.handler
          (th_handler h))
       n (th_t1 h)
     = Returned (th_ch h) (th_t2 h)
  (* 307 *)
  /\ run
       (Simplify.decl.Flambda.Continuation_handler.is_exn_handler
          (th_ch h))
       n (th_t2 h)
     = Returned (th_is_exn h) (th_t3 h)
  (* 308 *)
  /\ run (Simplify.decl.Flambda.Continuation_handler.is_cold (th_ch h))
       n (th_t3 h)
     = Returned (th_is_cold h) (th_t4 h)
  (* 309, 310 *)
  /\ run (open_params_text (th_ch h)) n (th_t4 h)
     = Returned (th_params h, th_hexpr h) (th_t5 h)
  (* 312 to 315 *)
  /\ run
       (Simplify.decl.Non_recursive_handler.create (th_cont h)
          (th_params h) Simplify.decl.Lifted_cont_params.empty
          (th_hexpr h) (th_is_exn h) (th_lc_can_be_lifted h)
          (th_is_cold h))
       n (th_t5 h)
     = Returned (th_nrh h) (th_t6 h)
  (* 2734 to 2736 *)
  /\ run
       (Simplify.decl.Original_handlers.create_non_recursive (th_nrh h))
       n (th_t6 h)
     = Returned (th_handlers h) (th_t7 h)
  (* 2552 to 2554 *)
  /\ run
       (Simplify.decl.Downwards_acc.get_and_clear_lifted_constants
          (en_dacc c))
       n (th_t7 h)
     = Returned (th_dacc1 h, th_prior h) (th_t8 h)
  (* 2555 *)
  /\ run (Simplify.decl.Downwards_acc.denv (th_dacc1 h)) n (th_t8 h)
     = Returned (th_denv0 h) (th_t9 h)
  (* 2556 to 2563 *)
  /\ run (can_be_lifted_text (th_handlers h) (th_denv0 h)) n (th_t9 h)
     = Returned (th_can_be_lifted h) (th_t10 h)
  (* 2576 *)
  /\ run
       (Simplify.decl.Downwards_env.increment_continuation_scope
          (th_denv0 h))
       n (th_t10 h)
     = Returned (th_denv_join h) (th_t11 h)
  (* 2577 *)
  /\ run
       (Simplify.decl.Downwards_env.increment_continuation_scope
          (th_denv_join h))
       n (th_t11 h)
     = Returned (th_denv_body0 h) (th_t12 h)
  (* 2580 *)
  /\ run (variables_defined_text (th_denv_body0 h)) n (th_t12 h)
     = Returned (th_vars h) (th_t13 h)
  (* 2581 *)
  /\ run (Simplify.decl.Lifted_cont_params.length (th_vars h)) n
       (th_t13 h)
     = Returned (th_cost h) (th_t14 h)
  (* 2583 to 2585 *)
  /\ run
       (Simplify.decl.Original_handlers.bound_continuations
          (th_handlers h))
       n (th_t14 h)
     = Returned (th_bound h) (th_t15 h)
  (* 2587 to 2589 *)
  /\ run
       (Simplify.decl.Downwards_env.define_continuations
          (th_can_be_lifted h) (th_denv_body0 h) (th_bound h))
       n (th_t15 h)
     = Returned (th_denv_defined h) (th_t16 h)
  (* 2590 *)
  /\ run
       (Simplify.decl.Downwards_env.add_lifting_cost (th_cost h)
          (th_denv_defined h))
       n (th_t16 h)
     = Returned (th_denv_cost h) (th_t17 h)
  (* 2591 *)
  /\ run
       (Simplify.decl.Original_handlers.can_be_lifted (th_handlers h))
       n (th_t17 h)
     = Returned (th_cbl_again h) (th_t18 h)
  (* 2593 to 2596 *)
  /\ run
       (Simplify.decl.Downwards_env.map_specialization_cost
          (Simplify.decl.Specialization_cost.add_continuations
             (th_cbl_again h) (th_handlers h))
          (th_denv_cost h))
       n (th_t18 h)
     = Returned (th_denv_body h) (th_t19 h)
  (* 2608 *)
  /\ run (Simplify.decl.Downwards_env.replay_history (th_denv_body h)) n
       (th_t19 h)
     = Returned (th_replay h) (th_t20 h).

(* The trace from the replay history on: six more computations. The first
   is the call that [still_recording_from] requires to answer
   [Still_recording], so the handlers of the data are those that the text
   was given. *)
Definition trace_from_replay (c : lc_call) (tr : body_trace) : Prop :=
  let n := th_n (bt_head tr) in
  (* 2609 to 2611 *)
  run
    (Simplify.decl.Replay_history.replay_continuation_mapping
       (th_replay (bt_head tr)))
    n (th_t20 (bt_head tr))
  = Returned Simplify.decl.Replay_history.Still_recording (bt_t21 tr)
  (* 2698 *)
  /\ run
       (Simplify.decl.Downwards_acc.with_denv (th_dacc1 (bt_head tr))
          (th_denv_body (bt_head tr)))
       n (bt_t21 tr)
     = Returned (bt_dacc2 tr) (bt_t22 tr)
  (* 2699 to 2703 *)
  /\ run (seen_text (th_can_be_lifted (bt_head tr)) (bt_dacc2 tr)) n (bt_t22 tr)
     = Returned (bt_dacc3 tr) (bt_t23 tr)
  (* 2705 *)
  /\ run (Simplify.decl.Downwards_acc.continuation_uses_env (bt_dacc3 tr))
       n (bt_t23 tr)
     = Returned (bt_cue tr) (bt_t24 tr)
  (* 2706 *)
  /\ run
       (Simplify.decl.Continuation_uses_env.record_continuation_arity
          (bt_cue tr) (th_handlers (bt_head tr)))
       n (bt_t24 tr)
     = Returned (bt_cue_arity tr) (bt_t25 tr)
  (* 2708 *)
  /\ run
       (Simplify.decl.Downwards_acc.with_continuation_uses_env
          (bt_dacc3 tr) (bt_cue_arity tr))
       n (bt_t25 tr)
     = Returned (bt_dacc_body tr) (bt_t26 tr).

(* ======================================================================== *)
(* 3. The call on the body                                                  *)
(* ======================================================================== *)

(* A call on the body as the text makes it: the state, the accumulator, the
   body and the callback, with the continuation and the parameters that the
   openings answered. *)
Record body_text_call : Type := {
  btc_s : ocaml_state;
  btc_dacc : DAt;
  btc_body : FlE;
  btc_cb : dtu_type;
  btc_cont : Kc;
  btc_bparams : BPs
}.

(* The record of data that the text builds (2710 to 2714). *)
Definition trace_data (tr : body_trace)
    : Simplify.Simplify_let_cont_expr.after_downwards_traversal_of_body_data
    :=
  let h := bt_head tr in
  {| Simplify.Simplify_let_cont_expr.denv_for_join := th_denv_join h;
     Simplify.Simplify_let_cont_expr.prior_lifted_constants :=
       th_prior h;
     Simplify.Simplify_let_cont_expr.handlers__ := th_handlers h |}.

(* The text's own callback (2717 to 2719):
   [after_downwards_traversal_of_body] at the fuel that the text reads where
   the trace ends, which is the fuel of the trace. *)
Definition trace_callback (c : lc_call) (f1 : fuel) (tr : body_trace)
    : dtu_type :=
  Simplify.Simplify_let_cont_expr.after_downwards_traversal_of_body
    (fuel_of_nat (th_n (bt_head tr)))
    (Simplify.Simplify_expr.simplify_expr f1) (en_dtu c) (trace_data tr).

(* The call on the body of a trace. *)
Definition trace_call (c : lc_call) (f1 : fuel) (tr : body_trace)
    : body_text_call :=
  {| btc_s := bt_t26 tr; btc_dacc := bt_dacc_body tr;
     btc_body := th_body (bt_head tr); btc_cb := trace_callback c f1 tr;
     btc_cont := th_cont (bt_head tr);
     btc_bparams := th_params (bt_head tr) |}.

(* The computation of a call on the body. *)
Definition body_computation (f1 : fuel) (bt : body_text_call)
    : M (SEt * DAt) :=
  Simplify.Simplify_expr.simplify_expr f1 (btc_dacc bt) (btc_body bt)
    (btc_cb bt).

(* A whole trace of an outer call: it starts as [trace_start] says and has
   its two parts. *)
Definition trace_holds (St : states) (c : lc_call) (tr : body_trace)
    : Prop :=
  trace_start St c (bt_head tr)
  /\ trace_to_replay c (bt_head tr)
  /\ trace_from_replay c tr.

(* The states of a trace: the state where it ends has [ok], comes after the
   state of the outer call, and holds the accumulator of the body, the body,
   the continuation, the parameters and the three parts of the data. *)
Definition trace_end_held (St : states) (c : lc_call) (tr : body_trace)
    : Prop :=
  ok St (bt_t26 tr)
  /\ stays St (en_s c) (bt_t26 tr)
  /\ held St (bt_t26 tr)
       (bt_dacc_body tr, th_body (bt_head tr), th_cont (bt_head tr),
        th_params (bt_head tr))
  /\ held St (bt_t26 tr)
       (th_denv_join (bt_head tr), th_prior (bt_head tr),
        th_handlers (bt_head tr)).

(* ======================================================================== *)
(* 4. The condition                                                         *)
(* ======================================================================== *)

(* Take any first part of a trace at the fuel [n] from [s1] on [lc]. If
   [Replay_history.replay_continuation_mapping] on its replay history
   returns at [n] from its ending state, the answer is [Still_recording]. *)
Definition still_recording_from (St : states) (c : lc_call) (n : nat)
    (s1 : ocaml_state) (lc : Simplify.decl.Flambda.Let_cont.t) : Prop :=
  forall (h : trace_head)
    (x : Simplify.decl.Replay_history.replay_result
           (Simplify.decl.Continuation.Map.t Kc))
    (s' : ocaml_state),
    th_n h = n ->
    th_s1 h = s1 ->
    th_let_cont h = lc ->
    trace_start St c h ->
    trace_to_replay c h ->
    run
      (Simplify.decl.Replay_history.replay_continuation_mapping
         (th_replay h))
      (th_n h) (th_t20 h)
    = Returned x s' ->
    x = Simplify.decl.Replay_history.Still_recording.

(* ======================================================================== *)
(* 5. The statement                                                         *)
(* ======================================================================== *)

(* At the states of record, the statement assumes [still_recording_from] and
   the conditions of [trace_start]. A return at [n] gives a trace that
   satisfies [trace_end_held], whose call on the body returns the same answer
   at the same state at [n]. *)
Definition to_body_same_run_statement : Prop :=
  forall (starts : run_start -> Prop) (c : lc_call) (f1 : fuel)
    (handler : NRHt) (occurrences : OCCt) (traps can_be_lifted : bool)
    (n : nat) (s1 : ocaml_state) (r : SEt * DAt) (s' : ocaml_state),
    let St := record_states starts in
    (* CR-someday mshinwell: This premise leaves out the runs in which
       [Replay_history.replay_continuation_mapping] answers [Replayed]; the
       text then looks at the handlers (Simplify_let_cont_expr.v, 2612 to
       2695). *)
    still_recording_from St c n s1
      (lc_term handler occurrences traps can_be_lifted) ->
    ok St s1 ->
    stays St (en_s c) s1 ->
    held St s1 (en_dacc c, lc_term handler occurrences traps can_be_lifted) ->
    run
      (Simplify.Simplify_let_cont_expr.simplify_let_cont
         (Simplify.Simplify_expr.simplify_expr f1) (en_dacc c)
         (lc_term handler occurrences traps can_be_lifted) (en_dtu c))
      n s1
    = Returned r s' ->
    exists tr : body_trace,
      th_n (bt_head tr) = n
      /\ th_s1 (bt_head tr) = s1
      /\ th_let_cont (bt_head tr)
         = lc_term handler occurrences traps can_be_lifted
      /\ trace_holds St c tr
      /\ trace_end_held St c tr
      /\ run (body_computation f1 (trace_call c f1 tr)) n (bt_t26 tr)
         = Returned r s'.
