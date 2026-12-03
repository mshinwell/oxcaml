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

(* THE ACCUMULATOR OF THE CALL ON THE HANDLER READS AS WHAT THE ANSWER
   OF THE JOIN READS AS, at a second trace of the way down of a
   [Let_cont] whose handler is kept, WHERE THE DECISIONS OF UNBOXING
   ANSWER THE ENVIRONMENT THAT THEY WERE GIVEN. Definitions and one
   statement; the proof is in SimplifyLetContKeptHandlerReadsProofs.v.

   WHY. The clause of that way down where no join is made
   ([let_cont_kept_no_join_asks_clause],
   SimplifyLetContKeptNoJoinSpec.v) asks, of every environment that
   the answer of the join reads as and that has [handler_made], that
   the accumulator of the call on the handler reads as it. Between
   the two, by the trace ([kept_end_holds],
   SimplifyLetContToKeptHandlerTraceSpec.v), the environment
   answered goes through [DE.with_code_age_relation] and
   [DE.bump_current_level_scope] and is given to
   [Unbox_continuation_params.make_decisions], WHICH ANSWERS AN
   ENVIRONMENT; that one is put in the accumulator by
   [DA.with_denv], and the accumulator goes through
   [DA.with_continuation_uses_env] and [DA.map_flow_acc] at the
   function that enters the continuation.
   SimplifyLetContHandlerReadsSpec.v says the same of the other arm,
   where the text makes no decision of unboxing.

   WHAT [make_decisions] DOES TO THE ENVIRONMENT, BY A READING OF THE
   OCAML TEXT. No theorem states it: the function is a declared
   call. simplify/unboxing/unbox_continuation_params.ml 84 to 155
   (and 157 on, which answers what that answers): for each parameter
   it makes a decision and gives the environment to
   [Build_unboxing_denv.denv_of_decision]
   (simplify/unboxing/build_unboxing_denv.ml 34 on). For a decision
   [Do_not_unbox] that function answers the environment given (its
   line 36). For a decision [Unbox] it answers an environment made
   by more calls: for each part an extra variable is defined
   ([DE.define_extra_variable]), and an equation on the parameter
   is added by a meet, or relations and equations of the primitives
   that read a tag. So where every decision is [Do_not_unbox] the
   environment answered is the one given; where one is [Unbox] and
   has a part, it knows names that the one given did not. (Whether
   a decision [Unbox] with no part can leave the environment as it
   was, I did not determine.)

   THE CONDITION ON THE RUN ([decisions_keep_env]): THE ENVIRONMENT
   THAT [make_decisions] ANSWERS IN THE TRACE IS THE ENVIRONMENT THAT
   IT WAS GIVEN. It is a condition that selects runs, as the
   conditions of the trace are, and no claim. RUNS WHERE THE
   ENVIRONMENT ANSWERED DIFFERS FROM THE ONE GIVEN ARE LEFT OUT. By
   the reading above: where a PART of a parameter is unboxed the
   environment answered defines extra variables, so such a run is
   left out; for a decision [Unbox] with NO part it is not
   determined whether the run is left out; where every decision is
   [Do_not_unbox] the environment answered is the one given. The
   handler of a run that is left out because a part is unboxed is
   simplified under an environment with extra variables, and what
   that environment reads as needs a statement of what
   [make_decisions] makes (the head of
   SimplifyLetContKeptExtraClausesSpec.v says that there is no such
   statement yet).
   HOW IT IS SAID: OF THE TRACE'S OWN CALL. The trace does not name
   the environment given to that call: it is under an "exists" of
   [kept_end_holds]. So the definition repeats the four equations
   of [kept_end_holds] that make what the call is given (the
   environment after [DE.bump_current_level_scope], the types that
   the lifting adds, the typing environment, the types of the
   parameters) and the equation of the call, and says: for every
   environment [henv1] that satisfies them, the environment
   answered is [henv1]. WITH THE TRACE HOLDING THERE IS EXACTLY ONE
   SUCH [henv1]: a run from one state at one fuel has one answer,
   and the first of the equations is a run from a state of the
   record of the trace.
   TESTED, by a test outside this tree, on 2 December 2026, on the
   compiler of this tree with a probe at the call of
   [make_decisions] in [prepare_dacc_for_handlers]
   (simplify_let_cont_expr.ml 1418 to 1422). THE PROGRAMS, eight
   sets: the 1021 .fl units of the tests of this tree and the 79
   implementations of the standard library, each at the default and
   at -O3, each with the binary join and with the n-way join.
   WHAT WAS COMPARED: the environment answered against the
   environment given, BY PHYSICAL EQUALITY of the two values;
   nothing in them was read. THE CALLS COUNTED are those that the
   test took to be of this arm (the sort is [Normal_or_exn], the
   answer of the join does not say "a single inlinable use", the
   handler is not an exception handler, no parameter is lifted):
   2825 to 42318 calls a set of the eight. THE ENVIRONMENT ANSWERED
   IS THE VALUE GIVEN AT EVERY CALL MET WITH NO DECISION [Unbox] (no
   parameter, or every decision [Do_not_unbox]: 1605 to 36595 calls
   a set), AND ANOTHER VALUE AT EVERY CALL MET WITH ONE (1220 to
   5724 calls a set).
   NOT SHOWN BY THAT TEST: where it is another value, THE CONTENTS OF
   THE TWO WERE NOT COMPARED, so the test does not say there that
   the condition fails (the reading of the text above says that the
   environment answered then knows names that the one given did
   not). A DECISION [Unbox] THAT BRINGS NO EXTRA PARAMETER WAS MET AT
   NO CALL, so what such a decision leaves is not answered by a
   run; no decision [Unbox] of a closure was met. What
   [make_decisions] does inside was not looked at. The calls where
   the text makes its decisions without [make_decisions] are not
   counted. The states are those of these runs.

   WHAT IS ASSUMED BESIDE IT, as on the other arm (the head of
   SimplifyLetContHandlerReadsSpec.v says each):
   1. the three claims of text on the accumulator
      ([handler_dacc_texts], of that file) and the two on the
      environment ([handler_denv_texts],
      SimplifyLetContHandlerEnvCallsSpec.v);
   2. THE TWO CLAIMS ON THE TYPING ENVIRONMENT, AT THE TWO CALLS OF
      EVERY SECOND TRACE ON THIS ARM ([kept_handler_env_claims_at]):
      [code_age_reads_at] and [bump_scope_reads_at] of
      SimplifyLetContHandlerEnvCallsSpec.v, at the fuel, the state
      and the values that the trace has for the call of
      [T.Typing_env.with_code_age_relation] and for the call of
      [T.Typing_env.bump_current_level_scope]: where the call
      returns, the environment answered reads as every environment
      of the model that the one given read as. They require this
      preservation at those calls; they do not say in general what
      the reading retains of the two fields. The head of that file
      says what was read, and WHAT WAS TESTED OF THEM, with the
      counts: OF ONE READING, which depends on neither, the
      environment answered read as the one given at every call of
      the runs where both read; A READING THAT CARRIES EITHER IS NOT
      TESTED. The calls of those runs are of every continuation,
      not sorted by arm.

   WHAT THE STATEMENT TAKES BESIDE THEM: the three laws of the
   readings and the landed claims of text of [DA.denv] and
   [DE.typing_env], as on the other arm; the two assumed keepings of
   the second trace and THE ONE MORE OF THIS ARM
   ([lifting_types_keep], SimplifyLetContToKeptHandlerTraceSpec.v).

   WHAT IS STATED ([kept_handler_accumulator_reads_statement]): of
   every second trace on the arm of a handler that is kept, after a
   first trace of which [trace_end_held] holds, and of which
   [decisions_keep_env] holds: the accumulator of the call on the
   handler reads, at the state of that call, as every environment
   of the model that the typing environment of the text of the
   environment that the join answered reads as, at the state after
   the join.

   NOT COVERED: a run where the environment that [make_decisions]
   answers differs from the one given (so a run in which a part of
   a parameter is unboxed); a kept exception handler (the trace
   leaves it out).

   REACH IS NOT GAINED HERE. The statement is of a trace given, under
   claims of text and two claims on the typing environment that are
   assumed (what was tested of them is said in the heads named
   above: the texts on made inputs, the two claims of one reading),
   and under a condition on the run that the runs counted above
   show at the calls with no decision [Unbox], and do not show at
   a call with one. Nothing here shows it of a run of the compiler.

   This file names declared functions of the Rocq text of Simplify
   and states and values of a trace. It writes out no call of that
   text but the five of [decisions_keep_env]: the CR above is for
   that.

   WHICH JOIN AND WHICH MEET are meant in this file: README.md of this
   folder, at those words. *)

From Stdlib Require Import ZArith List.
From OxCamlFlambda2Types Require Import FlambdaTypingEnv.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.env.Downwards_acc SimplifyPort.env.Downwards_env.
Require SimplifyPort.Simplify_let_cont_expr.
From SimplifyPort.decl Require Bound_parameters Continuation
  Continuation_uses Continuation_uses_env Downwards_acc Downwards_env
  Flambda2_types Flow Join_points Lifted_cont_params
  Unbox_continuation_params.
From SimplifyPortAgainstModel Require Import SimplifyReadingsSpec
  SimplifyExprStateLawsSpec SimplifyJoinUseEnvTextsSpec
  SimplifyValueTextsStatesSpec.
From SimplifyPortAgainstModel Require Import
  SimplifyLetContToBodyTraceSpec SimplifyLetContToHandlerTraceSpec
  SimplifyLetContToKeptHandlerTraceSpec SimplifyLetContHandlerEnvCallsSpec
  SimplifyLetContHandlerReadsSpec.
(* The names of the states, last. *)
From SimplifyPortAgainstModel Require Import SimplifyStatesSpec
  SimplifyCodesDecl SimplifyReachedSpec SimplifyTextCallsSpec.
Import ListNotations.

Local Abbreviation Tyt := SimplifyPort.decl.Flambda2_types.t.
Local Abbreviation ATt :=
  SimplifyPort.decl.Continuation_uses.arg_types_by_use_id.

(* ======================================================================== *)
(* 1. The two claims on the typing environment, at the two calls of         *)
(*    every second trace on the arm of a handler that is kept               *)
(* ======================================================================== *)

(* THE TWO CLAIMS OF SimplifyLetContHandlerEnvCallsSpec.v, AT THE CALLS
   OF THE TRACES OF THIS ARM: [handler_env_claims_at] of
   SimplifyLetContHandlerReadsSpec.v with [kept_handler_trace_holds]
   in the place of [handler_trace_holds]. The two calls are at the
   same fields of the record of the trace on the two arms. *)
(* ASSUMED, OF THE CALLS OF THE TRACES OF A RUN AND OF NO OTHER STATE.
   What is meant of the reading, what may fail and what was read are
   said at the two definitions. Tested: see the head, 2 (of one
   reading; the calls of the runs are not sorted by arm). *)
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

(* A CONDITION THAT SELECTS RUNS: THE ENVIRONMENT THAT
   [Unbox_continuation_params.make_decisions] ANSWERS IN THE TRACE IS
   THE ENVIRONMENT THAT IT WAS GIVEN. OF THE TRACE'S OWN CALL: for
   every environment [henv1] that satisfies the four equations of
   [kept_end_holds] that make what the call is given, and the
   equation of the call, the environment of the trace ([ht_henv]) is
   [henv1]. With the trace holding there is exactly one such
   [henv1]. The lines are of Simplify_let_cont_expr.v of the Rocq
   text. *)
(* A CONDITION ON THE RUN, NOT A CLAIM. MEANT: the equality: the
   environment that [make_decisions] answers is the one that it was
   given. It is not "no decision is [Unbox]". By a reading of
   simplify/unboxing/unbox_continuation_params.ml 84 to 155 and of
   simplify/unboxing/build_unboxing_denv.ml 34 on: the function
   answers the environment given where every decision is
   [Do_not_unbox]. FALSE of a run in which a part of a parameter is
   unboxed: the environment answered defines extra variables. Of a
   decision [Unbox] with no part it is not determined.
   Tested: see the head (by physical equality; the value given at
   every call met with no decision [Unbox], another value at every
   call met with one). *)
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

(* OF A SECOND TRACE ON THE ARM OF A HANDLER THAT IS KEPT, IN WHICH THE
   DECISIONS ANSWER THE ENVIRONMENT GIVEN: THE ACCUMULATOR OF THE CALL
   ON THE HANDLER READS, AT THE STATE OF THAT CALL, AS EVERY
   ENVIRONMENT OF THE MODEL THAT THE TYPING ENVIRONMENT OF THE TEXT OF
   THE ENVIRONMENT THAT THE JOIN ANSWERED READS AS, AT THE STATE AFTER
   THE JOIN. *)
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
    (* The three keepings of the second trace on this arm. *)
    enter_flow_keeps St ->
    lifting_fold_keeps St ->
    lifting_types_keep St ->
    (* The two claims on the typing environment. *)
    kept_handler_env_claims_at St Rs Xs ->
    trace_end_held St c tr ->
    kept_handler_trace_holds St tr ht ->
    (* The condition on the decisions of unboxing. *)
    decisions_keep_env ht ->
    forall target : Typing_env.t,
      env_reads (Rs (ht_u19 ht))
        (port_de_te Xs (ht_u19 ht) (JPd.handler_env (ht_join ht))) target ->
      accumulator_reads (Rs (ht_u34 ht)) (ht_dacc_h ht) target.
