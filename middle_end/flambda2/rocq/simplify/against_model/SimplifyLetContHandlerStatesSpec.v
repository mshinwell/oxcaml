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

(* This file describes the states of a second trace between the declared
   call of the join and the call of the simplifier on the handler, on the way
   down of a [Let_cont] whose handler is simplified under the environment of
   its one inlinable use. A second trace ([handler_trace],
   SimplifyLetContToHandlerTraceSpec.v) holds the states and values of the
   calls of the Rocq text from the callback of the body to that call on the
   handler; a first trace ([body_trace], SimplifyLetContToBodyTraceSpec.v)
   precedes it. README.md explains the terms Rocq text of Simplify, reading,
   [ok], held, [stays] and states of record, and says which join and which
   meet are meant.

   [handler_trace_states_statement], proved in
   SimplifyLetContHandlerStatesProofs.v, assumes [trace_end_held] of the
   first trace and [handler_trace_holds] of the second: the second trace's
   equations hold, and the state where the callback of the body is called has
   [ok], comes after the end of the first trace and holds the callback's
   inputs. It also assumes [enter_flow_keeps] and [lifting_fold_keeps], at
   every argument, fuel and state, and concludes [handler_mid_held].
   SimplifyLetContHandlerReadsSpec.v needs these states to carry a reading of
   the environment that the join answers to the accumulator of the call on
   the handler.

   The file follows no file of the compiler. *)

From Stdlib Require Import ZArith List.
From Simplify Require Import Port_monad Kit_laws.
From Simplify.decl Require Downwards_env Flambda2_types Join_points.
From SimplifyAgainstModel Require Import
  SimplifyLetContToBodyTraceSpec SimplifyLetContToHandlerTraceSpec.
(* The names of the states, last. *)
From SimplifyAgainstModel Require Import SimplifyStatesSpec
  SimplifyCodesDecl SimplifyReachedSpec SimplifyTextCallsSpec.
Import ListNotations.

(* Four states have [ok]: the state after the join, holding its handler
   environment; the states of the calls of [DE.with_code_age_relation] and
   [DE.bump_current_level_scope], holding their inputs; and the state after
   the second call, holding its answer. The first call comes after the join,
   and the call on the handler after the second. *)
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

(* At the states of record, [trace_end_held] and [handler_trace_holds],
   together with [enter_flow_keeps] and [lifting_fold_keeps], imply
   [handler_mid_held]. *)
Definition handler_trace_states_statement : Prop :=
  forall (starts : run_start -> Prop) (c : lc_call) (tr : body_trace)
    (ht : handler_trace),
    let St := record_states starts in
    trace_end_held St c tr ->
    enter_flow_keeps St ->
    lifting_fold_keeps St ->
    handler_trace_holds St tr ht ->
    handler_mid_held St ht.
