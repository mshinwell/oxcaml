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

(* The theorem here, proved in SimplifyLetContHandlerReadsProofs.v, is about
   the way down of a [Let_cont] that is not recursive, on the branch where the
   join reports a single inlinable use. A first trace records the calls of the
   text up to the call on the body (SimplifyLetContToBodyTraceSpec.v). A
   second trace records the calls from the body's callback to the call on the
   handler (SimplifyLetContToHandlerTraceSpec.v). README.md explains the terms
   reading, claim of text, the accumulator and states of record, and says
   which join and meet are meant.

   [handler_accumulator_reads_statement] concludes, of a second trace, that
   each reading of the typing environment of the handler environment that
   the join answers, at the state after the join, is a reading of the
   accumulator of the call on the handler, at the state of that call.
   This gives the accumulator reading needed by [let_cont_asks_clause]
   (SimplifyLetContClausesSpec.v) and [let_cont_one_use_asks_clause]
   (SimplifyLetContHandlerOneUseSpec.v) when the chosen handler environment
   is a reading of the join's answer.

   The theorem is stated at the states of record. It assumes the claims of
   text [handler_dacc_texts] and [handler_denv_texts]
   (SimplifyLetContHandlerEnvCallsSpec.v), [value_text_claims] at the reading
   of every state, and [handler_env_claims_at]; these claims are unproved. It
   assumes the laws [expr_state_laws], [type_env_follow] and [reading_held],
   and that two computations of the second trace keep the states where they
   return ([enter_flow_keeps], [lifting_fold_keeps]). *)

From Stdlib Require Import ZArith List.
From OxCamlFlambda2Types Require Import FlambdaTypingEnv.
From Simplify Require Import Port_monad Kit_laws.
Require Simplify.env.Downwards_acc Simplify.env.Downwards_env.
From Simplify.decl Require Bound_parameters Continuation
  Continuation_uses_env Downwards_acc Downwards_env Flambda2_types Flow
  Join_points.
From SimplifyAgainstModel Require Import SimplifyReadingsSpec
  SimplifyExprStateLawsSpec SimplifyJoinUseEnvTextsSpec
  SimplifyValueTextsStatesSpec.
From SimplifyAgainstModel Require Import
  SimplifyLetContToBodyTraceSpec SimplifyLetContToHandlerTraceSpec
  SimplifyLetContHandlerEnvCallsSpec SimplifyLetContHandlerStatesSpec.
(* The names of the states are imported last. *)
From SimplifyAgainstModel Require Import SimplifyStatesSpec
  SimplifyCodesDecl SimplifyReachedSpec SimplifyTextCallsSpec.
Import ListNotations.

Module DAt := Simplify.env.Downwards_acc.

(* ======================================================================== *)
(* 1. Three claims of text on the accumulator                               *)
(* ======================================================================== *)

Record handler_dacc_texts (Xs : ocaml_state -> expr_readings) : Prop := {
  (* At the reading of every state [sx], [DA.with_denv] runs as its text:
     the claim [text_da_with_denv] of SimplifySwitchContractsSpec.v, taken at
     the reading of each state. Text: env/Downwards_acc.v 240 to 241; the
     original: simplify/env/downwards_acc.ml 124. *)
  text_da_with_denv_at :
    forall (sx : ocaml_state) (dacc : DAd.t) (denv : DEd.t),
      runs_as_text (DAd.with_denv dacc denv) (da_text (Xs sx))
        (DAt.with_denv (da_text (Xs sx) dacc) denv);
  (* At the reading of every state [sx], [DA.with_continuation_uses_env]
     runs as its text. Text: env/Downwards_acc.v 269 to 271; the original:
     simplify/env/downwards_acc.ml 126 to 127. *)
  text_da_with_continuation_uses_env :
    forall (sx : ocaml_state) (dacc : DAd.t) (cue : CUEd.t),
      runs_as_text (DAd.with_continuation_uses_env dacc cue)
        (da_text (Xs sx))
        (DAt.with_continuation_uses_env (da_text (Xs sx) dacc) cue);
  (* At the reading of every state [sx], [DA.map_flow_acc] runs as its text
     at the functions that [simplify_handler] gives it where it enters a
     continuation ([enter_flow_text], SimplifyLetContToHandlerTraceSpec.v).
     [text_da_map_flow_acc] of [texts] (SimplifyExprContractsSpec.v) claims
     this of every function, at one reading. Text: env/Downwards_acc.v 205
     to 208; the original: simplify/env/downwards_acc.ml 120. *)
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

(* Of every second trace, [code_age_reads_at] and [bump_scope_reads_at]
   (SimplifyLetContHandlerEnvCallsSpec.v) hold at the calls that the texts of
   [DE.with_code_age_relation] and [DE.bump_current_level_scope] make there,
   at the fuel of the trace and the states [ht_u21] and [ht_u22]. Each says
   that where the call returns, the environment answered has, at the state
   after, every reading that the one given has at the state of the call. They
   are assumed at the calls of the traces only. *)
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

(* Of a second trace after a first trace: each reading of the typing
   environment of the join's handler environment, at the state after the
   join, is a reading of the accumulator of the call on the handler, at the
   state of that call. *)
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
