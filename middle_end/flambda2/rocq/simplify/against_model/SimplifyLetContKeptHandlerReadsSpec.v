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

(* CR mshinwell: the definition [decisions_keep_env] repeats five
   equations of [kept_end_holds]
   (SimplifyLetContToKeptHandlerTraceSpec.v, whose file has its own
   CR): five calls of the body of [prepare_dacc_for_handlers] of
   Simplify_let_cont_expr.v (its lines 1959, 2016, 2020, 2021 and
   2024 to 2027), in the order of that text, each applied to fields
   of the record of the second trace or to a value that the
   definition names. ONE ARGUMENT IS WRITTEN OUT AS THAT TEXT BUILDS
   IT: the [Non_recursive] argument of [make_decisions], the
   argument types of the uses with those of the lifted parameters
   appended. That file follows
   middle_end/flambda2/simplify/simplify_let_cont_expr.ml (Git blob
   1e6776fc47b1065bac6f7441cda8d138509731a2), a file under the
   compiler's licence (LGPL-2.1 with the special exception on linking,
   the file LICENSE at the root of this repository). The head above
   is the MIT head of this folder. Which notice should this file
   carry: the donor's head, this one, or both with separately scoped
   notices? *)

(* The theorem here, [kept_handler_accumulator_reads_statement], proved in
   SimplifyLetContKeptHandlerReadsProofs.v, is about the way down of a
   [Let_cont] that is not recursive and whose handler is kept: the answer of
   the join does not say "a single inlinable use". README.md explains the
   terms reading, contract, model, Rocq text of Simplify and accumulator,
   and which join and which meet this file means.

   It is stated of a second trace on this arm ([kept_handler_trace_holds],
   SimplifyLetContToKeptHandlerTraceSpec.v): the computations of the text
   from the first trace's body callback to the call on the handler, including
   [Unbox_continuation_params.make_decisions]. It concludes that every
   reading of the typing environment of the environment that the join
   answers is a reading of the accumulator of the call on the handler. The
   clause [let_cont_kept_no_join_asks_clause] (SimplifyLetContKeptNoJoinSpec.v)
   asks for this of the readings that satisfy [handler_made].
   SimplifyLetContHandlerReadsSpec.v states the same of the other arm.

   The theorem assumes [decisions_keep_env], that [make_decisions] answers
   the environment that it was given, and the claims
   [kept_handler_env_claims_at] below. As on the other arm, it assumes that
   some declared functions run as their Rocq text ([handler_dacc_texts],
   [handler_denv_texts], [value_text_claims]), three laws of the readings
   ([expr_state_laws], [type_env_follow], [reading_held]), and the premises
   [enter_flow_keeps] and [lifting_fold_keeps] on functions of the trace;
   on this arm it also assumes [lifting_types_keep]. *)

From Stdlib Require Import ZArith List.
From OxCamlFlambda2Types Require Import FlambdaTypingEnv.
From Simplify Require Import Port_monad Kit_laws.
Require Simplify.env.Downwards_acc Simplify.env.Downwards_env.
Require Simplify.Simplify_let_cont_expr.
From Simplify.decl Require Bound_parameters Continuation
  Continuation_uses Continuation_uses_env Downwards_acc Downwards_env
  Flambda2_types Flow Join_points Lifted_cont_params
  Unbox_continuation_params.
From SimplifyAgainstModel Require Import SimplifyReadingsSpec
  SimplifyExprStateLawsSpec SimplifyJoinUseEnvTextsSpec
  SimplifyValueTextsStatesSpec.
From SimplifyAgainstModel Require Import
  SimplifyLetContToBodyTraceSpec SimplifyLetContToHandlerTraceSpec
  SimplifyLetContToKeptHandlerTraceSpec SimplifyLetContHandlerEnvCallsSpec
  SimplifyLetContHandlerReadsSpec.
(* The names of the states, last. *)
From SimplifyAgainstModel Require Import SimplifyStatesSpec
  SimplifyCodesDecl SimplifyReachedSpec SimplifyTextCallsSpec.
Import ListNotations.

Local Abbreviation Tyt := Simplify.decl.Flambda2_types.t.
Local Abbreviation ATt :=
  Simplify.decl.Continuation_uses.arg_types_by_use_id.

(* ======================================================================== *)
(* 1. The two claims on the typing environment, at the two calls of         *)
(*    every second trace on the arm of a handler that is kept               *)
(* ======================================================================== *)

(* At every second trace on this arm, [code_age_reads_at] and
   [bump_scope_reads_at] (SimplifyLetContHandlerEnvCallsSpec.v) hold at the
   calls of [T.Typing_env.with_code_age_relation] and
   [T.Typing_env.bump_current_level_scope]: where such a call returns, every
   reading of the environment given is a reading of the one answered. This
   is [handler_env_claims_at] of SimplifyLetContHandlerReadsSpec.v with
   [kept_handler_trace_holds] in place of [handler_trace_holds]. It is
   assumed of the calls of the traces of a run, at no other state. *)
Definition kept_handler_env_claims_at (St : states)
    (Rs : ocaml_state -> readings) (Xs : ocaml_state -> expr_readings)
    : Prop :=
  forall (tr : body_trace) (ht : handler_trace),
    kept_handler_trace_holds St tr ht ->
    let n := hh_n (hm_head (hp_mid (ht_prep ht))) in
    code_age_reads_at Rs
      (port_de_te Xs (ht_u21 ht) (JPd.handler_env (ht_join ht))) (ht_car ht)
      n (ht_u21 ht)
    /\ bump_scope_reads_at Rs (port_de_te Xs (ht_u22 ht) (ht_henv0 ht)) n
         (ht_u22 ht).

(* ======================================================================== *)
(* 2. The condition on the decisions of unboxing                            *)
(* ======================================================================== *)

(* A condition that selects runs: the environment that
   [Unbox_continuation_params.make_decisions] answers in the trace,
   [ht_henv], is the one that it was given, which [kept_end_holds] binds
   under an "exists". The lines are those of Simplify_let_cont_expr.v. By a
   reading of simplify/unboxing/unbox_continuation_params.ml lines 84 to 155
   and 157 on, and of simplify/unboxing/build_unboxing_denv.ml line 34 on,
   the condition holds where every decision is [Do_not_unbox] (line 36
   there) and fails where a part of a parameter is unboxed, since extra
   variables are then defined. In the compiler the call is at
   simplify_let_cont_expr.ml lines 1418 to 1422. *)
(* CR-someday mshinwell: [decisions_keep_env] at a decision [Unbox] that
   unboxes no part of a parameter is not settled: no statement says whether
   it holds. *)
Definition decisions_keep_env (ht : handler_trace) : Prop :=
  let pp := ht_prep ht in
  let md := hp_mid pp in
  let n := hh_n (hm_head md) in
  forall (henv1 : DEd.t) (lt : ATt) (tenv_h : TEd.t) (ptypes : list Tyt)
    (uc : ocaml_state),
    (* 1959 *)
    run (DEd.bump_current_level_scope (ht_henv0 ht)) n (ht_u22 ht)
    = Returned henv1 (ht_u23 ht) ->
    (* 2016; the function is at 367 *)
    run (LC.arg_types_by_use_id_for_lifting LCPd.empty (hm_use_list md)) n
      (ht_u23 ht)
    = Returned lt (ht_u24 ht) ->
    (* 2020 *)
    run (DEd.typing_env henv1) n (ht_u24 ht) = Returned tenv_h (ht_u25 ht) ->
    (* 2021 *)
    run (TEd.find_params tenv_h (hp_params_incl pp)) n (ht_u25 ht)
    = Returned ptypes uc ->
    (* 2024 to 2027 *)
    run
      (UCP.make_decisions (UCP.Non_recursive (hm_arg_types md ++ lt)) henv1
         (hp_params_incl pp) ptypes)
      n uc
    = Returned (ht_henv ht, ht_decisions ht) (ht_u26 ht) ->
    ht_henv ht = henv1.

(* ======================================================================== *)
(* 3. The accumulator of the call on the handler                            *)
(* ======================================================================== *)

(* At a second trace on this arm, after a first trace of which
   [trace_end_held] holds: every reading, at the state after the join, of
   the typing environment that [port_de_te] gives the environment that the
   join answered is a reading of the accumulator of the call on the handler
   ([accumulator_reads]), at the state of that call. *)
Definition kept_handler_accumulator_reads_statement : Prop :=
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
    (* Premises on three functions of the trace. *)
    enter_flow_keeps St ->
    lifting_fold_keeps St ->
    lifting_types_keep St ->
    (* The two claims on the typing environment. *)
    kept_handler_env_claims_at St Rs Xs ->
    trace_end_held St c tr ->
    kept_handler_trace_holds St tr ht ->
    (* CR-someday mshinwell: this premise leaves out runs in which
       [make_decisions] answers another environment, for example where a
       part of a parameter is unboxed, which defines an extra variable. Such
       a run needs a statement of the environment that [make_decisions]
       answers. *)
    decisions_keep_env ht ->
    forall target : Typing_env.t,
      env_reads (Rs (ht_u19 ht))
        (port_de_te Xs (ht_u19 ht) (JPd.handler_env (ht_join ht))) target ->
      accumulator_reads (Rs (ht_u34 ht)) (ht_dacc_h ht) target.
