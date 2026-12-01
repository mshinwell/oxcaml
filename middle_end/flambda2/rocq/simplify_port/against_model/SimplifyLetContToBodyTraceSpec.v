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

(* THE WAY DOWN OF A [Let_cont] THAT IS NOT RECURSIVE, FIRST PART OF THE
   WALK: from the text of [simplify_let_cont] (Simplify_let_cont_expr.v
   of the Rocq text, 2722 to 2753, with [split_non_recursive_let_cont],
   299 to 316, and [simplify_let_cont0], 2542 to 2719) to its call of
   the simplifier on the body. Proved:
   SimplifyLetContToBodyTraceProofs.v.

   WHAT IS STATED ([to_body_same_run_statement]), at the states of
   record: IF the text of [simplify_let_cont] returns at an execution
   fuel [n], from a state with [ok] that comes after the state of the
   outer call and holds the accumulator and the [Let_cont], THEN there
   is a trace at that [n] from that state, and the call of the
   simplifier on the body, run AT THAT [n] from the state where the
   trace ends, returns THE SAME ANSWER AT THE SAME STATE. One way, of a
   normal return: nothing of a raise or of a run out of fuel, and no
   converse.
   THE OUTER CALL ([lc_call]): the state at which the simplifier was
   called on the term, the accumulator and the [down_to_up] given.
   THE TRACE ([trace_head], [body_trace], [trace_to_replay],
   [trace_from_replay]): each of the twenty-six computations that the
   text runs on that path, in the text's order, returned what the text
   binds, at the same fuel [n] and from the state where the one before
   ended. Twenty-four are one declared call each; two are conditional
   sub-expressions of the text taken whole ([can_be_lifted_text],
   [seen_text]). THE CALL ON THE BODY ([trace_call]) is the simplifier
   at the lower fuel on the accumulator that the last call answered,
   on the body that the opening answered, and on THE TEXT'S OWN
   CLOSURE ([trace_callback]: [after_downwards_traversal_of_body] at
   the fuel read, the same simplifier, the [down_to_up] of the outer
   call and the record of data that the text builds).
   ALSO SAID OF THE TRACE ([trace_end_held]): the state where it ends
   has [ok], comes after the state of the outer call and holds the
   accumulator of the body, the body, the continuation and the
   parameters that the openings answered and the three parts of the
   data.

   THE PREMISE. No keeping is assumed of a call: each call of the
   path is in the list of record. One premise,
   [still_recording_from], A CONDITION THAT SELECTS ONE BRANCH OF THE
   RUN: where [Replay_history.replay_continuation_mapping] returns at
   the actual call of a trace of this run (the fuel, the state and
   the [Let_cont] of the statement), it answers [Still_recording]. A
   run in which that call answers [Replayed] is left out (the text
   then looks at the handlers, 2612 to 2695).
   NO READING IS TAKEN: nothing here is read as a term or an
   environment of the model.

   THE LINES are of Simplify_let_cont_expr.v of the Rocq text. *)

From Stdlib Require Import ZArith List.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.Simplify_expr SimplifyPort.Simplify_let_cont_expr.
From SimplifyPort.decl Require Bound_parameters Continuation
  Continuation_uses_env Downwards_acc Downwards_env Flambda
  Lifted_constant_state Lifted_cont_params Non_recursive_handler
  Num_occurrences Or_unknown Original_handlers Replay_history
  Simplified_expr Simplify_common Specialization_cost.
From SimplifyPortAgainstModel Require Import SimplifyStatesSpec
  SimplifyCodesDecl SimplifyReachedSpec SimplifyTextCallsSpec.
Import ListNotations.

Local Abbreviation DAt := SimplifyPort.decl.Downwards_acc.t.
Local Abbreviation DEt := SimplifyPort.decl.Downwards_env.t.
Local Abbreviation SEt := SimplifyPort.decl.Simplified_expr.t.
Local Abbreviation Kc := SimplifyPort.decl.Continuation.t.
Local Abbreviation FlE := SimplifyPort.decl.Flambda.Expr.t.
Local Abbreviation BPs := SimplifyPort.decl.Bound_parameters.t.
Local Abbreviation LCSt := SimplifyPort.decl.Lifted_constant_state.t.
Local Abbreviation LCPt := SimplifyPort.decl.Lifted_cont_params.t.
Local Abbreviation NRHt :=
  SimplifyPort.decl.Flambda.Non_recursive_let_cont_handler.t.
Local Abbreviation CHt := SimplifyPort.decl.Flambda.Continuation_handler.t.
Local Abbreviation NRt := SimplifyPort.decl.Non_recursive_handler.t.
Local Abbreviation OHt := SimplifyPort.decl.Original_handlers.t.
Local Abbreviation RHt := SimplifyPort.decl.Replay_history.t.
Local Abbreviation CUEt := SimplifyPort.decl.Continuation_uses_env.t.
Local Abbreviation OCCt :=
  (SimplifyPort.decl.Or_unknown.t SimplifyPort.decl.Num_occurrences.t).
Local Abbreviation dtu_type :=
  (SimplifyPort.decl.Simplify_common.down_to_up SEt).

(* ======================================================================== *)
(* 0. The outer call and the term                                           *)
(* ======================================================================== *)

(* THE OUTER CALL: the state at which the simplifier was called on the
   term, the accumulator and the [down_to_up] given. *)
Record lc_call : Type := {
  en_s : ocaml_state;
  en_dacc : DAt;
  en_dtu : dtu_type
}.

(* The [Let_cont] that is not recursive, of its four parts. *)
Definition lc_term (handler : NRHt) (occurrences : OCCt)
    (traps can_be_lifted : bool) : SimplifyPort.decl.Flambda.Let_cont.t :=
  SimplifyPort.decl.Flambda.Non_recursive handler occurrences traps
    can_be_lifted.

(* ======================================================================== *)
(* 1. Five sub-expressions of the text                                      *)
(* ======================================================================== *)

(* The two openings, as [split_non_recursive_let_cont] has them (302
   to 304 and 309, 310): each opener at the function that returns what
   it is given. *)
Definition open_cont_text (handler : NRHt) : M (Kc * FlE) :=
  SimplifyPort.decl.Flambda.Non_recursive_let_cont_handler.pattern_match
    handler (fun cont body => ret (cont, body)).

Definition open_params_text (ch : CHt) : M (BPs * FlE) :=
  SimplifyPort.decl.Flambda.Continuation_handler.pattern_match ch
    (fun params handler => ret (params, handler)).

(* "can_be_lifted", as [simplify_let_cont0] has it (2556 to 2563): the
   second call is made only where the first answers [true]. *)
Definition can_be_lifted_text (handlers : OHt) (denv : DEt) : M bool :=
  let! tmp1 := SimplifyPort.decl.Original_handlers.can_be_lifted handlers in
  and_then tmp1
    (let! tmp2 :=
       SimplifyPort.decl.Downwards_env.has_seen_a_non_liftable_continuation
         denv
     in
     ret (negb tmp2)).

(* The accumulator that has seen a continuation that is not to be
   lifted, as [simplify_let_cont0] has it (2699 to 2703). *)
Definition seen_text (can_be_lifted : bool) (dacc : DAt) : M DAt :=
  if can_be_lifted
  then ret dacc
  else
    SimplifyPort.decl.Downwards_acc.map_denv dacc
      SimplifyPort.decl.Downwards_env.set_has_seen_a_non_liftable_continuation.

(* One declared call under a shorter name (2580; the name is long). *)
Definition variables_defined_text (denv : DEt) : M LCPt :=
  SimplifyPort.decl.Downwards_env.variables_defined_in_current_continuation
    denv.

(* ======================================================================== *)
(* 2. The trace                                                             *)
(* ======================================================================== *)

(* THE VALUES AND THE STATES OF ONE RUN OF THE PATH: the execution
   fuel; the [Let_cont] and the state from which the text of
   [simplify_let_cont] runs; then, for each computation of the path,
   what it answered and the state where it ended. *)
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

(* THE SAME FROM THE REPLAY HISTORY ON: the first part, then what the
   six computations more answered and where each ended. *)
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
    : SimplifyPort.decl.Flambda.Let_cont.t :=
  lc_term (th_handler h) (th_occurrences h) (th_traps h)
    (th_lc_can_be_lifted h).

(* WHERE A TRACE STARTS: a state with [ok] that comes after the state
   of the outer call and holds the accumulator of that call and
   the [Let_cont]. *)
Definition trace_start (St : states) (c : lc_call) (h : trace_head)
    : Prop :=
  ok St (th_s1 h)
  /\ stays St (en_s c) (th_s1 h)
  /\ held St (th_s1 h) (en_dacc c, th_let_cont h).

(* THE TRACE, TO THE REPLAY HISTORY: twenty computations, each run at
   the fuel of the trace from the state where the one before ended,
   each returning what the text binds. The lines are of
   Simplify_let_cont_expr.v of the Rocq text. *)
Definition trace_to_replay (c : lc_call) (h : trace_head) : Prop :=
  let n := th_n h in
  (* 302 to 304 *)
  run (open_cont_text (th_handler h)) n (th_s1 h)
  = Returned (th_cont h, th_body h) (th_t1 h)
  (* 306 *)
  /\ run
       (SimplifyPort.decl.Flambda.Non_recursive_let_cont_handler.handler
          (th_handler h))
       n (th_t1 h)
     = Returned (th_ch h) (th_t2 h)
  (* 307 *)
  /\ run
       (SimplifyPort.decl.Flambda.Continuation_handler.is_exn_handler
          (th_ch h))
       n (th_t2 h)
     = Returned (th_is_exn h) (th_t3 h)
  (* 308 *)
  /\ run (SimplifyPort.decl.Flambda.Continuation_handler.is_cold (th_ch h))
       n (th_t3 h)
     = Returned (th_is_cold h) (th_t4 h)
  (* 309, 310 *)
  /\ run (open_params_text (th_ch h)) n (th_t4 h)
     = Returned (th_params h, th_hexpr h) (th_t5 h)
  (* 312 to 315 *)
  /\ run
       (SimplifyPort.decl.Non_recursive_handler.create (th_cont h)
          (th_params h) SimplifyPort.decl.Lifted_cont_params.empty
          (th_hexpr h) (th_is_exn h) (th_lc_can_be_lifted h)
          (th_is_cold h))
       n (th_t5 h)
     = Returned (th_nrh h) (th_t6 h)
  (* 2734 to 2736 *)
  /\ run
       (SimplifyPort.decl.Original_handlers.create_non_recursive (th_nrh h))
       n (th_t6 h)
     = Returned (th_handlers h) (th_t7 h)
  (* 2552 to 2554 *)
  /\ run
       (SimplifyPort.decl.Downwards_acc.get_and_clear_lifted_constants
          (en_dacc c))
       n (th_t7 h)
     = Returned (th_dacc1 h, th_prior h) (th_t8 h)
  (* 2555 *)
  /\ run (SimplifyPort.decl.Downwards_acc.denv (th_dacc1 h)) n (th_t8 h)
     = Returned (th_denv0 h) (th_t9 h)
  (* 2556 to 2563 *)
  /\ run (can_be_lifted_text (th_handlers h) (th_denv0 h)) n (th_t9 h)
     = Returned (th_can_be_lifted h) (th_t10 h)
  (* 2576 *)
  /\ run
       (SimplifyPort.decl.Downwards_env.increment_continuation_scope
          (th_denv0 h))
       n (th_t10 h)
     = Returned (th_denv_join h) (th_t11 h)
  (* 2577 *)
  /\ run
       (SimplifyPort.decl.Downwards_env.increment_continuation_scope
          (th_denv_join h))
       n (th_t11 h)
     = Returned (th_denv_body0 h) (th_t12 h)
  (* 2580 *)
  /\ run (variables_defined_text (th_denv_body0 h)) n (th_t12 h)
     = Returned (th_vars h) (th_t13 h)
  (* 2581 *)
  /\ run (SimplifyPort.decl.Lifted_cont_params.length (th_vars h)) n
       (th_t13 h)
     = Returned (th_cost h) (th_t14 h)
  (* 2583 to 2585 *)
  /\ run
       (SimplifyPort.decl.Original_handlers.bound_continuations
          (th_handlers h))
       n (th_t14 h)
     = Returned (th_bound h) (th_t15 h)
  (* 2587 to 2589 *)
  /\ run
       (SimplifyPort.decl.Downwards_env.define_continuations
          (th_can_be_lifted h) (th_denv_body0 h) (th_bound h))
       n (th_t15 h)
     = Returned (th_denv_defined h) (th_t16 h)
  (* 2590 *)
  /\ run
       (SimplifyPort.decl.Downwards_env.add_lifting_cost (th_cost h)
          (th_denv_defined h))
       n (th_t16 h)
     = Returned (th_denv_cost h) (th_t17 h)
  (* 2591 *)
  /\ run
       (SimplifyPort.decl.Original_handlers.can_be_lifted (th_handlers h))
       n (th_t17 h)
     = Returned (th_cbl_again h) (th_t18 h)
  (* 2593 to 2596 *)
  /\ run
       (SimplifyPort.decl.Downwards_env.map_specialization_cost
          (SimplifyPort.decl.Specialization_cost.add_continuations
             (th_cbl_again h) (th_handlers h))
          (th_denv_cost h))
       n (th_t18 h)
     = Returned (th_denv_body h) (th_t19 h)
  (* 2608 *)
  /\ run (SimplifyPort.decl.Downwards_env.replay_history (th_denv_body h)) n
       (th_t19 h)
     = Returned (th_replay h) (th_t20 h).

(* THE TRACE, FROM THE REPLAY HISTORY: six computations more. The
   first is the call of which [still_recording_at] is asked: it
   answers [Still_recording], so the handlers of the data are those
   that the text was given. *)
Definition trace_from_replay (c : lc_call) (tr : body_trace) : Prop :=
  let n := th_n (bt_head tr) in
  (* 2609 to 2611 *)
  run
    (SimplifyPort.decl.Replay_history.replay_continuation_mapping
       (th_replay (bt_head tr)))
    n (th_t20 (bt_head tr))
  = Returned SimplifyPort.decl.Replay_history.Still_recording (bt_t21 tr)
  (* 2698 *)
  /\ run
       (SimplifyPort.decl.Downwards_acc.with_denv (th_dacc1 (bt_head tr))
          (th_denv_body (bt_head tr)))
       n (bt_t21 tr)
     = Returned (bt_dacc2 tr) (bt_t22 tr)
  (* 2699 to 2703 *)
  /\ run (seen_text (th_can_be_lifted (bt_head tr)) (bt_dacc2 tr)) n (bt_t22 tr)
     = Returned (bt_dacc3 tr) (bt_t23 tr)
  (* 2705 *)
  /\ run (SimplifyPort.decl.Downwards_acc.continuation_uses_env (bt_dacc3 tr))
       n (bt_t23 tr)
     = Returned (bt_cue tr) (bt_t24 tr)
  (* 2706 *)
  /\ run
       (SimplifyPort.decl.Continuation_uses_env.record_continuation_arity
          (bt_cue tr) (th_handlers (bt_head tr)))
       n (bt_t24 tr)
     = Returned (bt_cue_arity tr) (bt_t25 tr)
  (* 2708 *)
  /\ run
       (SimplifyPort.decl.Downwards_acc.with_continuation_uses_env
          (bt_dacc3 tr) (bt_cue_arity tr))
       n (bt_t25 tr)
     = Returned (bt_dacc_body tr) (bt_t26 tr).

(* ======================================================================== *)
(* 3. The call on the body                                                  *)
(* ======================================================================== *)

(* THE CALL ON THE BODY, AS THE TEXT HAS IT: the state, the
   accumulator, the body, the callback; the continuation and the
   parameters that the openings made. *)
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
    : SimplifyPort.Simplify_let_cont_expr.after_downwards_traversal_of_body_data
    :=
  let h := bt_head tr in
  {| SimplifyPort.Simplify_let_cont_expr.denv_for_join := th_denv_join h;
     SimplifyPort.Simplify_let_cont_expr.prior_lifted_constants :=
       th_prior h;
     SimplifyPort.Simplify_let_cont_expr.handlers__ := th_handlers h |}.

(* THE TEXT'S OWN CLOSURE (2717 to 2719): the callback of the body, at
   the fuel that the text reads where the trace ends, which is the
   execution fuel of the trace. *)
Definition trace_callback (c : lc_call) (f1 : fuel) (tr : body_trace)
    : dtu_type :=
  SimplifyPort.Simplify_let_cont_expr.after_downwards_traversal_of_body
    (fuel_of_nat (th_n (bt_head tr)))
    (SimplifyPort.Simplify_expr.simplify_expr f1) (en_dtu c) (trace_data tr).

(* The body's call of a trace. *)
Definition trace_call (c : lc_call) (f1 : fuel) (tr : body_trace)
    : body_text_call :=
  {| btc_s := bt_t26 tr; btc_dacc := bt_dacc_body tr;
     btc_body := th_body (bt_head tr); btc_cb := trace_callback c f1 tr;
     btc_cont := th_cont (bt_head tr);
     btc_bparams := th_params (bt_head tr) |}.

(* The computation of a call on the body. *)
Definition body_computation (f1 : fuel) (bt : body_text_call)
    : M (SEt * DAt) :=
  SimplifyPort.Simplify_expr.simplify_expr f1 (btc_dacc bt) (btc_body bt)
    (btc_cb bt).

(* A TRACE OF AN OUTER CALL, WHOLE: it starts as [trace_start] says
   and has its two parts. *)
Definition trace_holds (St : states) (c : lc_call) (tr : body_trace)
    : Prop :=
  trace_start St c (bt_head tr)
  /\ trace_to_replay c (bt_head tr)
  /\ trace_from_replay c tr.

(* WHAT IS SAID OF THE STATES, of a trace: the state where it ends
   has [ok], comes after the state of the outer call and
   holds the accumulator of the body, the body, the continuation and
   the parameters, and the three parts of the data. *)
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

(* A CONDITION THAT SELECTS ONE BRANCH OF THE RUN, at the actual call:
   where [Replay_history.replay_continuation_mapping] returns, on the
   replay history of a trace of the outer call that runs at the fuel
   [n] from the state [s1] on the [Let_cont] [lc], at that fuel and
   from the state where the first part of the trace ends, it answers
   [Still_recording]. Not a claim about the compiler: a run in which
   that call answers [Replayed] is left out. *)
Definition still_recording_from (St : states) (c : lc_call) (n : nat)
    (s1 : ocaml_state) (lc : SimplifyPort.decl.Flambda.Let_cont.t) : Prop :=
  forall (h : trace_head)
    (x : SimplifyPort.decl.Replay_history.replay_result
           (SimplifyPort.decl.Continuation.Map.t Kc))
    (s' : ocaml_state),
    th_n h = n ->
    th_s1 h = s1 ->
    th_let_cont h = lc ->
    trace_start St c h ->
    trace_to_replay c h ->
    run
      (SimplifyPort.decl.Replay_history.replay_continuation_mapping
         (th_replay h))
      (th_n h) (th_t20 h)
    = Returned x s' ->
    x = SimplifyPort.decl.Replay_history.Still_recording.

(* ======================================================================== *)
(* 5. The statement                                                         *)
(* ======================================================================== *)

(* THE FIRST PART OF THE WALK, OF ONE EXECUTION, at the states of
   record: if the text of [simplify_let_cont] returns at the fuel [n]
   from a state as [trace_start] says, there is a trace at that fuel
   from that state, with what is said of its states, and the body's
   call of that trace returns the same answer at the same state when
   it is run AT THAT FUEL from the state where the trace ends. *)
Definition to_body_same_run_statement : Prop :=
  forall (starts : run_start -> Prop) (c : lc_call) (f1 : fuel)
    (handler : NRHt) (occurrences : OCCt) (traps can_be_lifted : bool)
    (n : nat) (s1 : ocaml_state) (r : SEt * DAt) (s' : ocaml_state),
    let St := record_states starts in
    still_recording_from St c n s1
      (lc_term handler occurrences traps can_be_lifted) ->
    ok St s1 ->
    stays St (en_s c) s1 ->
    held St s1 (en_dacc c, lc_term handler occurrences traps can_be_lifted) ->
    run
      (SimplifyPort.Simplify_let_cont_expr.simplify_let_cont
         (SimplifyPort.Simplify_expr.simplify_expr f1) (en_dacc c)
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
