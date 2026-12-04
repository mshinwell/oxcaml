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

(* CR mshinwell: ONE SUB-EXPRESSION OF Simplify_let_cont_expr.v IS
   WRITTEN OUT in the third claim of [handler_dacc_texts]
   ([text_da_enter_flow]): the function that [simplify_handler] gives
   [DA.map_flow_acc] where it enters the continuation, which is the
   declared [Flow.Acc.enter_continuation] given four arguments (its
   lines 2067 to 2070; it is the function of [enter_flow_text] of
   SimplifyLetContToHandlerTraceSpec.v, whose file has its own CR).
   That file follows
   middle_end/flambda2/simplify/simplify_let_cont_expr.ml (Git blob
   1e6776fc47b1065bac6f7441cda8d138509731a2), a file under the
   compiler's licence (LGPL-2.1 with the special exception on linking,
   the file LICENSE at the root of this repository). The head above
   is the MIT head of this folder. Which notice should this file
   carry: the donor's head, this one, or both with separately scoped
   notices? *)

(* THE ACCUMULATOR OF THE CALL ON THE HANDLER READS AS WHAT THE ANSWER
   OF THE JOIN READS AS, at a second trace of the way down of a
   [Let_cont] whose handler is simplified under the environment of
   its one inlinable use. Definitions and one statement; the proof
   is in SimplifyLetContHandlerReadsProofs.v.

   WHY. The clause of that way down asks that the accumulator of the
   call on the handler reads as the environment of the handler
   ([let_cont_asks_clause], SimplifyLetContClausesSpec.v;
   [let_cont_one_use_asks_clause],
   SimplifyLetContHandlerOneUseSpec.v), and the statement of
   [compute_handler_env] says what the answer of the join reads as.
   Between the two, by the trace ([end_holds],
   SimplifyLetContToHandlerTraceSpec.v), the environment answered
   goes through [DE.with_code_age_relation] and
   [DE.bump_current_level_scope], is put in the accumulator by
   [DA.with_denv], and the accumulator goes through
   [DA.with_continuation_uses_env] and [DA.map_flow_acc] at the
   function that enters the continuation.

   WHAT IS ASSUMED HERE.
   1. THREE CLAIMS OF TEXT ON THE ACCUMULATOR ([handler_dacc_texts]),
      each in the form of [with_replay_history_text]
      (SimplifyJoinUseEnvTextsSpec.v): at every fuel and from every
      state, the text of the accumulator read at any state. Two are
      landed claims, repeated with the reading of a state
      ([DA.with_denv], [DA.map_flow_acc] at one family of
      functions). ONE IS NEW: [DA.with_continuation_uses_env] runs
      as its text. IT IS TESTED ON MADE INPUTS, not on the calls of
      a run, by a test outside this tree, on 1 and 2 December 2026:
      the compiler's function against the function that Rocq
      extracts from the text, the two answers compared word for
      word, on 121 inputs (11 accumulators, each with the uses
      environment of each): 0 differ. The test was linked with a
      build of the extracted text of 26 November 2026; the
      definition of the text and the function of the compiler that
      it compares are the same text there and in the compiler of
      the runs that the head of
      SimplifyLetContHandlerEnvCallsSpec.v counts.
   2. THE TWO CLAIMS ON THE TYPING ENVIRONMENT, AT THE TWO CALLS OF
      EVERY SECOND TRACE ([handler_env_claims_at]):
      [code_age_reads_at] and [bump_scope_reads_at] of
      SimplifyLetContHandlerEnvCallsSpec.v, at the fuel, the state
      and the values that the trace has for the call of
      [T.Typing_env.with_code_age_relation] and for the call of
      [T.Typing_env.bump_current_level_scope]. THEY ARE OF THE CALLS
      OF THE TRACES OF A RUN AND OF NO OTHER STATE. The head of that
      file says, in capitals, what they mean of the reading of an
      environment, and WHAT WAS TESTED OF THEM, with the counts: OF
      ONE READING, which depends neither on the code age relation
      nor on the scope, the environment answered read as the one given
      at every call of the runs where both read; where neither
      reads nothing was compared; A READING THAT CARRIES THE
      RELATION OR THE SCOPES IS NOT TESTED. The calls of those runs
      are of every continuation, not sorted by arm.

   WHAT THE STATEMENT TAKES BESIDE THEM:
   - three laws of the readings: the text of an environment held
     follows the states ([expr_state_laws],
     SimplifyExprStateLawsSpec.v); the reading of a typing
     environment held follows the states ([type_env_follow],
     SimplifyStatesSpec.v); the typing environment of the text of an
     environment held is held ([reading_held] at [port_de_te]; over
     a machine it is the law [g_de_te_held] of
     SimplifyJoinUseEnvPremiseSpec.v);
   - the two claims of text of SimplifyLetContHandlerEnvCallsSpec.v
     ([handler_denv_texts]);
   - the landed claims of text of [DA.denv] and [DE.typing_env], at
     the reading of every state ([value_text_claims],
     SimplifyValueTextsStatesSpec.v);
   - the two assumed keepings of the second trace.

   WHAT IS STATED ([handler_accumulator_reads_statement]): of every
   second trace after a first trace of which [trace_end_held] holds,
   the accumulator of the call on the handler reads, at the state
   of that call, as every environment of the model that the typing
   environment of the text of the environment that the join
   answered reads as, at the state after the join.

   IT IS OF THE TRACE OF SimplifyLetContToHandlerTraceSpec.v, which
   is of a handler that is simplified under the environment of its
   one inlinable use. Nothing here is of a handler that is kept.

   This file names functions of the Rocq text of Simplify and states
   and values of a trace. It writes out no call of that text but the
   one function of the third claim of text: the CR above is for
   that.

   WHICH JOIN AND WHICH MEET are meant in this file: README.md of this
   folder, at those words. *)

From Stdlib Require Import ZArith List.
From OxCamlFlambda2Types Require Import FlambdaTypingEnv.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.env.Downwards_acc SimplifyPort.env.Downwards_env.
From SimplifyPort.decl Require Bound_parameters Continuation
  Continuation_uses_env Downwards_acc Downwards_env Flambda2_types Flow
  Join_points.
From SimplifyPortAgainstModel Require Import SimplifyReadingsSpec
  SimplifyExprStateLawsSpec SimplifyJoinUseEnvTextsSpec
  SimplifyValueTextsStatesSpec.
From SimplifyPortAgainstModel Require Import
  SimplifyLetContToBodyTraceSpec SimplifyLetContToHandlerTraceSpec
  SimplifyLetContHandlerEnvCallsSpec SimplifyLetContHandlerStatesSpec.
(* The names of the states, last. *)
From SimplifyPortAgainstModel Require Import SimplifyStatesSpec
  SimplifyCodesDecl SimplifyReachedSpec SimplifyTextCallsSpec.
Import ListNotations.

Module DAt := SimplifyPort.env.Downwards_acc.

(* ======================================================================== *)
(* 1. Three claims of text on the accumulator                               *)
(* ======================================================================== *)

Record handler_dacc_texts (Xs : ocaml_state -> expr_readings) : Prop := {
  (* REPEATED, WITH THE READING OF A STATE: [DA.with_denv] runs as its
     text, the text of the accumulator read at any state [sx]. *)
  (* ASSUMED. ASKED AT EVERY FUEL AND FROM EVERY STATE. It is
     [text_da_with_denv] of SimplifySwitchContractsSpec.v, with the
     reading of a state. Text: env/Downwards_acc.v 240 to 241; the
     original: simplify/env/downwards_acc.ml 124. Tested: said there,
     of one reading. *)
  text_da_with_denv_at :
    forall (sx : ocaml_state) (dacc : DAd.t) (denv : DEd.t),
      runs_as_text (DAd.with_denv dacc denv) (da_text (Xs sx))
        (DAt.with_denv (da_text (Xs sx) dacc) denv);
  (* [DA.with_continuation_uses_env] runs as its text, the text of the
     accumulator read at any state [sx]. *)
  (* ASSUMED. ASKED AT EVERY FUEL AND FROM EVERY STATE. Text:
     env/Downwards_acc.v 269 to 271; the original:
     simplify/env/downwards_acc.ml 126 to 127.
     MAY FAIL IF the reading of the declared type as the text's record
     is not the compiler's value field for field, or if the text no
     longer follows the original (the Git blob in its head).
     Tested: see the head, 1 (on made inputs; not on the calls of a
     run). *)
  text_da_with_continuation_uses_env :
    forall (sx : ocaml_state) (dacc : DAd.t) (cue : CUEd.t),
      runs_as_text (DAd.with_continuation_uses_env dacc cue)
        (da_text (Xs sx))
        (DAt.with_continuation_uses_env (da_text (Xs sx) dacc) cue);
  (* REPEATED, AT ONE FAMILY OF FUNCTIONS AND WITH THE READING OF A
     STATE: [DA.map_flow_acc] runs as its text at the function that
     the text gives it where a handler is entered ([enter_flow_text],
     SimplifyLetContToHandlerTraceSpec.v), the text of the accumulator
     read at any state [sx]. *)
  (* ASSUMED. ASKED AT EVERY FUEL AND FROM EVERY STATE. The landed
     [text_da_map_flow_acc] of [texts] (SimplifyExprContractsSpec.v)
     is of every function and of one reading; this one is of that
     family only. Text: env/Downwards_acc.v 205 to 208; the original:
     simplify/env/downwards_acc.ml 120. Tested: said there, of one
     reading. *)
  text_da_enter_flow :
    forall (sx : ocaml_state) (dacc : DAd.t) (cont : Kd.t)
      (is_recursive is_exn_handler : bool) (params : BPd.t),
      runs_as_text
        (enter_flow_text dacc cont is_recursive is_exn_handler params)
        (da_text (Xs sx))
        (DAt.map_flow_acc (da_text (Xs sx) dacc)
           (FAd.enter_continuation cont is_recursive is_exn_handler params))
}.

(* ======================================================================== *)
(* 2. The two claims on the typing environment, at the two calls of         *)
(*    every second trace                                                    *)
(* ======================================================================== *)

(* THE TWO CLAIMS OF SimplifyLetContHandlerEnvCallsSpec.v, AT THE CALLS
   OF THE TRACES: of every second trace, [code_age_reads_at] at the
   call that the text of [DE.with_code_age_relation] makes there (the
   fuel of the trace; the state [ht_u21]; the typing environment of
   the text of the environment that the join answered, read at that
   state; the relation [ht_car]), and [bump_scope_reads_at] at the
   call that the text of [DE.bump_current_level_scope] makes there
   (the state [ht_u22]; the typing environment of the text of
   [ht_henv0], read at that state). *)
(* ASSUMED, OF THE CALLS OF THE TRACES OF A RUN AND OF NO OTHER STATE.
   What is meant of the reading, what may fail and what was read are
   said at the two definitions. Tested: see the head, 2 (of one
   reading; the calls of the runs are not sorted by arm). *)
Definition handler_env_claims_at (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings) : Prop :=
  forall (tr : body_trace) (ht : handler_trace),
    handler_trace_holds St tr ht ->
    let n := hh_n (hm_head (hp_mid (ht_prep ht))) in
    code_age_reads_at Rs
      (port_de_te Xs (ht_u21 ht) (JPd.handler_env (ht_join ht))) (ht_car ht)
      n (ht_u21 ht)
    /\ bump_scope_reads_at Rs (port_de_te Xs (ht_u22 ht) (ht_henv0 ht)) n
         (ht_u22 ht).

(* ======================================================================== *)
(* 3. The accumulator of the call on the handler                            *)
(* ======================================================================== *)

(* OF A SECOND TRACE: THE ACCUMULATOR OF THE CALL ON THE HANDLER READS,
   AT THE STATE OF THAT CALL, AS EVERY ENVIRONMENT OF THE MODEL THAT
   THE TYPING ENVIRONMENT OF THE TEXT OF THE ENVIRONMENT THAT THE JOIN
   ANSWERED READS AS, AT THE STATE AFTER THE JOIN. *)
Definition handler_accumulator_reads_statement : Prop :=
  forall (starts : run_start -> Prop) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings) (Us : ocaml_state -> up_readings)
    (Ws : ocaml_state -> rewrite_readings) (c : lc_call) (tr : body_trace)
    (ht : handler_trace),
    let St := record_states starts in
    (* Three laws of the readings. *)
    expr_state_laws St Xs Us Ws ->
    type_env_follow St Rs ->
    reading_held St (port_de_te Xs) ->
    (* The claims of text. *)
    handler_denv_texts Xs ->
    handler_dacc_texts Xs ->
    (forall s : ocaml_state, value_text_claims (Xs s)) ->
    (* The two keepings of the second trace. *)
    enter_flow_keeps St ->
    lifting_fold_keeps St ->
    (* The two claims on the typing environment. *)
    handler_env_claims_at St Rs Xs ->
    trace_end_held St c tr ->
    handler_trace_holds St tr ht ->
    forall target : Typing_env.t,
      env_reads (Rs (ht_u19 ht))
        (port_de_te Xs (ht_u19 ht) (JPd.handler_env (ht_join ht))) target ->
      accumulator_reads (Rs (ht_u34 ht)) (ht_dacc_h ht) target.
