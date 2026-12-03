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

(* THE STATES OF A SECOND TRACE BETWEEN THE JOIN AND THE CALL ON THE
   HANDLER, of the way down of a [Let_cont] whose handler is
   simplified under the environment of its one inlinable use. A
   definition and one statement; the proof is in
   SimplifyLetContHandlerStatesProofs.v.

   WHY. The statement of one run from the callback of the body to
   the call on the handler ([to_handler_same_run_statement],
   SimplifyLetContToHandlerTraceSpec.v) says of the states of a
   second trace what [handler_end_held] says: of the state of the
   call on the handler, and of the state of the declared call of the
   join. To carry the reading of the environment that the join
   answered to the accumulator of the call on the handler
   (SimplifyLetContHandlerReadsSpec.v), the states between are
   needed: that they have [ok], hold what the calls there are given,
   and come one after the other.

   WHAT IS STATED ([handler_trace_states_statement]): of EVERY second
   trace ([handler_trace_holds]) after a first trace of which
   [trace_end_held] holds (SimplifyLetContToBodyTraceSpec.v),
   [handler_mid_held]: the state after the declared call of the join
   has [ok] and holds the environment that the join answered; the
   states of the calls of [DE.with_code_age_relation] and of
   [DE.bump_current_level_scope] have [ok] and hold what those calls
   are given; the state after the second has [ok] and holds the
   environment that it answered; the state of the first comes after
   the state after the join, and the state of the call on the
   handler comes after the state after the second. With the two
   assumed keepings of the second trace ([enter_flow_keeps],
   [lifting_fold_keeps]).

   IT IS OF A TRACE GIVEN, NOT OF A RUN OF THE TEXT: the equations of
   the trace are premises, and the proof walks them from the start
   of the trace, each by the keeping of its call. No text is run.

   This file follows no file of the compiler: it names states and
   values of a trace (SimplifyLetContToHandlerTraceSpec.v) and
   writes out no call of the Rocq text of Simplify.

   WHICH JOIN AND WHICH MEET are meant in this file: README.md of this
   folder, at those words. *)

From Stdlib Require Import ZArith List.
From SimplifyPort Require Import Port_monad Kit_laws.
From SimplifyPort.decl Require Downwards_env Flambda2_types Join_points.
From SimplifyPortAgainstModel Require Import
  SimplifyLetContToBodyTraceSpec SimplifyLetContToHandlerTraceSpec.
(* The names of the states, last. *)
From SimplifyPortAgainstModel Require Import SimplifyStatesSpec
  SimplifyCodesDecl SimplifyReachedSpec SimplifyTextCallsSpec.
Import ListNotations.

(* WHAT IS SAID OF THE STATES OF A SECOND TRACE BETWEEN THE JOIN AND THE
   CALL ON THE HANDLER. The state after the declared call of the join
   has [ok] and holds the environment that the join answered; the
   state of the call of [DE.with_code_age_relation] comes after it,
   has [ok] and holds what that call is given; the state of the call
   of [DE.bump_current_level_scope] has [ok] and holds what that
   call is given; the state after it has [ok] and holds the
   environment that it answered; and the state of the call on the
   handler comes after that one. *)
Definition handler_mid_held (St : states) (ht : handler_trace) : Prop :=
  ok St (ht_u19 ht)
  /\ held St (ht_u19 ht) (JPd.handler_env (ht_join ht))
  /\ stays St (ht_u19 ht) (ht_u21 ht)
  /\ ok St (ht_u21 ht)
  /\ held St (ht_u21 ht) (ht_car ht, JPd.handler_env (ht_join ht))
  /\ ok St (ht_u22 ht)
  /\ held St (ht_u22 ht) (ht_henv0 ht)
  /\ ok St (ht_u23 ht)
  /\ held St (ht_u23 ht) (ht_henv ht)
  /\ stays St (ht_u23 ht) (ht_u34 ht).

(* THE STATES OF A SECOND TRACE, FROM ITS START: of every second trace
   after a first trace whose end holds what [trace_end_held] says,
   [handler_mid_held]. With the two assumed keepings of the second
   trace. *)
Definition handler_trace_states_statement : Prop :=
  forall (starts : run_start -> Prop) (c : lc_call) (tr : body_trace)
    (ht : handler_trace),
    let St := record_states starts in
    trace_end_held St c tr ->
    enter_flow_keeps St ->
    lifting_fold_keeps St ->
    handler_trace_holds St tr ht ->
    handler_mid_held St ht.
