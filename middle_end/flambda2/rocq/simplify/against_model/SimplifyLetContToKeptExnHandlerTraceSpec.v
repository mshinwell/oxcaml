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

(* THE WAY DOWN OF A [Let_cont] THAT IS NOT RECURSIVE, SECOND PART OF
   THE WALK ON THE TWO ARMS OF AN EXCEPTION HANDLER THAT IS KEPT: from
   the callback of the body's call of a first trace
   (SimplifyLetContToBodyTraceSpec.v) to the call of the simplifier
   on the handler, by the calls of the text, where the handler of the
   first trace IS AN EXCEPTION HANDLER and the answer of the join
   does not say "a single inlinable use". Proved:
   SimplifyLetContToKeptExnHandlerTraceProofs.v. THE ARM OF A HANDLER
   THAT IS KEPT AND IS NO EXCEPTION HANDLER is
   SimplifyLetContToKeptHandlerTraceSpec.v, whose head leaves these
   two out (its lines 1999 to 2004 and 2008 to 2010). Taken from that
   file and from SimplifyLetContToHandlerTraceSpec.v by name: the
   head, the middle and the preparation of the second trace, the
   record of the trace, the four conditions before the test of line
   2000, the two claims and the keepings.

   THE TWO ARMS (the text, 1996 to 2010). Where the handler is an
   exception handler, the text reads of the join's answer whether
   the continuation ESCAPES ([Join_points.escapes]):
   - IT ESCAPES: THE HANDLER STAYS AN EXCEPTION HANDLER. Nothing is
     unboxed (the decisions are those of
     [make_do_not_unbox_decisions]); the continuation is entered in
     the accumulator of the flow as an exception handler; the record
     of the handler that the text makes after the handler's call
     says "an exception handler" ([trace_exn_k]).
   - IT DOES NOT ESCAPE: THE HANDLER IS DEMOTED. The accumulator is
     given to the declared [DA.demote_exn_handler] with the
     continuation, and from there the text does what it does for a
     handler that is no exception handler: it decides what to unbox,
     enters the continuation as no exception handler, and the record
     of the handler says "no exception handler".

   WHAT IS STATED: two statements, one for each arm
   ([to_kept_exn_handler_same_run_statement],
   [to_kept_demoted_handler_same_run_statement]), each in the form of
   [to_kept_handler_same_run_statement]. Where the text's own
   callback of the body's call of a first trace ([trace_callback]),
   called from a state with [ok] that comes after the state where the
   first trace ends and holds what the callback is called on, RETURNS
   at an execution fuel, the handler of the first trace is an
   exception handler, and the conditions hold: there is a second
   trace of that run on that arm, each computation returning at that
   fuel from the state where the one before ended; and the call of
   the simplifier on the handler, with the text's own closure for its
   callback, returned at that fuel, from the state where the second
   trace ends, the same answer at the same state. ONE WAY; OF A
   NORMAL RETURN; AT ONE EXECUTION FUEL. Nothing is stated of a run
   that raises or that is out of fuel, and no converse.

   THE CALLBACK OF THE HANDLER'S CALL. Where the handler is demoted
   it is that of the arm of a handler that is no exception handler
   ([trace_handler_callback] of SimplifyLetContToHandlerTraceSpec.v),
   at the record of this trace. Where the handler stays an exception
   handler it is [trace_exn_handler_callback]: the same closures of
   the text with [true] for the one argument that says so. Rocq
   compares each with the call of the text, by conversion, at the
   last step of the proof.

   THE CONDITIONS THAT SELECT THE BRANCH. The first four are those of
   SimplifyLetContToKeptHandlerTraceSpec.v ([not_lifting_at],
   [uses_recorded_at], [sort_normal_at], [not_single_inlinable_at]).
   Then:
   5. THE HANDLER IS AN EXCEPTION HANDLER, A PREMISE
      ([th_is_exn (bt_head tr) = true]: of what the declared
      [Continuation_handler.is_exn_handler] answered in the first
      trace).
   6. [escapes_at], or [not_escapes_at]: where the declared call of
      the join returns, its answer says that the continuation
      escapes, or that it does not. With 5 and 6 the text takes line
      2001, or line 2003.
   Each of 1 to 4 and 6 is of the actual call of this run and says:
   where that call returns, it answers so. NO INSTANCE OF THE
   CONDITIONS IS SUPPLIED.

   WHAT IS ASSUMED BESIDE THE CONDITIONS: the two claims about
   declared constructors and the two keepings of the inlined arm
   ([create_answers_record],
   [create_non_recursive_answers_constructor]; [enter_flow_keeps],
   [lifting_fold_keeps]); and, where the handler is demoted, the
   keeping [lifting_types_keep] of
   SimplifyLetContToKeptHandlerTraceSpec.v (an assumed keeping, of
   every list of lifted parameters and every list of uses). None is
   taken here from the list of record, and no instance of any is
   supplied.

   WHAT THE TRACES DO NOT SAY. Of the answer of the join they say two
   fields (the mark "a single inlinable use" and whether the
   continuation escapes); of [make_do_not_unbox_decisions],
   [demote_exn_handler] and [make_decisions] that each returned:
   each is a declared call, and what it computes is not said. NO
   READING IS TAKEN: nothing here is read as a term or an environment
   of the model. REACH IS NOT GAINED BY THIS FILE: it states runs of
   the text only. The clause of the way down over the trace of the
   first arm is SimplifyLetContKeptExnClausesSpec.v. NO CLAUSE IS
   OVER THE TRACE OF THE DEMOTED ARM: the uses of a handler that is
   demoted are [Apply_cont]s with a trap action, and the clause of
   the way up of an [Apply_cont] of the one choice of the induction
   (SimplifyExprCorrectSpec.v, [asks_up_apply_cont]) asks that the
   [Apply_cont] has no trap action; the text of that way up clears
   the trap action that names a demoted handler
   (Simplify_common.v, [clear_demoted_trap_action]), and no
   statement here is of that. So no term with a use of a demoted
   handler is in that choice: on such a term a case of the demoted
   arm fits with no other case.

   THE LINES are of Simplify_let_cont_expr.v of the Rocq text.

   WHICH JOIN AND WHICH MEET are meant in this file: README.md of this
   folder, at those words. *)

From Stdlib Require Import ZArith List.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.Simplify_expr SimplifyPort.Simplify_let_cont_expr.
From SimplifyPort.decl Require Are_lifting_conts Bound_parameters
  Continuation Continuation_extra_params_and_args Continuation_uses
  Continuation_uses_env Downwards_acc Downwards_env Flambda Flambda2_types
  Flow Join_points Lifted_constant_state Lifted_cont_params List
  Non_recursive_handler One_continuation_use Original_handlers
  Simplified_expr Simplify_common Unbox_continuation_params.
From SimplifyPortAgainstModel Require Import
  SimplifyLetContToBodyTraceSpec SimplifyLetContToHandlerTextCopy
  SimplifyLetContToHandlerTraceSpec SimplifyLetContToKeptHandlerTraceSpec.
(* The names of the states, last. *)
From SimplifyPortAgainstModel Require Import SimplifyStatesSpec
  SimplifyCodesDecl SimplifyReachedSpec SimplifyTextCallsSpec.
Import ListNotations.

Local Abbreviation DAt := SimplifyPort.decl.Downwards_acc.t.
Local Abbreviation DEt := SimplifyPort.decl.Downwards_env.t.
Local Abbreviation SEt := SimplifyPort.decl.Simplified_expr.t.
Local Abbreviation CUEt := SimplifyPort.decl.Continuation_uses_env.t.
Local Abbreviation ATt :=
  SimplifyPort.decl.Continuation_uses.arg_types_by_use_id.
Local Abbreviation JRt := SimplifyPort.decl.Join_points.result.
Local Abbreviation TEt := SimplifyPort.decl.Flambda2_types.Typing_env.t.
Local Abbreviation dtu_type :=
  (SimplifyPort.decl.Simplify_common.down_to_up SEt).
Local Abbreviation k_type := (DAt -> SEt -> CUEt -> M (SEt * DAt)).

Local Abbreviation Tyt := SimplifyPort.decl.Flambda2_types.t.

(* ======================================================================== *)
(* 1. The second trace where the handler stays an exception handler         *)
(* ======================================================================== *)

(* THE END, ON THE ARM OF AN EXCEPTION HANDLER THAT IS KEPT AND STAYS
   ONE: fourteen computations after a preparation, each run at the
   fuel of the trace from the state where the one before ended. The
   first is the declared call of the join; its answer does NOT say "a
   single inlinable use" and SAYS THAT THE CONTINUATION ESCAPES
   ([Join_points.escapes]). After the four that make the environment
   of the handler as the join answered it, NOTHING IS UNBOXED: the
   decisions are what the declared
   [Unbox_continuation_params.make_do_not_unbox_decisions] answers on
   the parameters, and the environment of the handler is the one that
   the four made. The seven last are those of [simplify_handler];
   THE CONTINUATION IS ENTERED IN THE ACCUMULATOR OF THE FLOW AS AN
   EXCEPTION HANDLER (the last computation). THE RECORD OF THE TRACE
   IS THAT OF THE INLINED ARM (SimplifyLetContToHandlerTraceSpec.v);
   its fields [ht_alc], [ht_u24], [ht_dacc3] and [ht_u25] are not
   used. The lines are of Simplify_let_cont_expr.v of the Rocq
   text. *)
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

(* A SECOND TRACE ON THAT ARM, WHOLE, after a first trace: the head,
   the middle and the preparation of the inlined arm, and the end
   above. *)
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

(* THE TEXT'S OWN CLOSURES AT THE VALUES OF THE TWO TRACES, FOR A
   HANDLER THAT STAYS AN EXCEPTION HANDLER: [trace_k],
   [trace_handler_callback] and [trace_handler_call] of
   SimplifyLetContToHandlerTraceSpec.v with [true] in the place of
   [false] for the one argument of the closure of lines 2353 to 2398
   that says whether the handler is an exception handler (the record
   of the handler that the closure makes has it, 2368). The argument
   [false] of [handler_cb_text] says "not recursive" and stays. *)
Definition trace_exn_k (c : lc_call) (f1 : fuel) (tr : body_trace)
    (ht : handler_trace) : k_type :=
  let h1 := bt_head tr in
  let pp := ht_prep ht in
  let md := hp_mid pp in
  let hd := hm_head md in
  handler_k_text (More (hp_f4 pp))
    (SimplifyPort.Simplify_expr.simplify_expr f1)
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

(* THE END, ON THE ARM OF AN EXCEPTION HANDLER THAT IS KEPT AND IS
   DEMOTED: eighteen computations after a preparation. The first is
   the declared call of the join; its answer does NOT say "a single
   inlinable use" and SAYS THAT THE CONTINUATION DOES NOT ESCAPE.
   After the four that make the environment of the handler as the
   join answered it ([henv1]), THE ACCUMULATOR IS GIVEN TO THE
   DECLARED [DA.demote_exn_handler] WITH THE CONTINUATION (its answer
   is the field [ht_dacc3] of the record), and from there the text
   does what it does for a handler that is no exception handler
   ([kept_end_holds] of SimplifyLetContToKeptHandlerTraceSpec.v): it
   decides what to unbox, and the continuation is entered in the
   accumulator of the flow as no exception handler. The field
   [ht_alc] of the record is not used. *)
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

(* A SECOND TRACE ON THAT ARM, WHOLE, after a first trace. *)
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

(* TWO CONDITIONS, EACH OF WHICH SELECTS ONE BRANCH OF THE RUN (2000),
   in the form of [not_single_inlinable_at]
   (SimplifyLetContToKeptHandlerTraceSpec.v): after the five
   computations of a preparation, where the declared call of the join
   (1946, 1947) returns, its answer says that the continuation
   escapes; or that it does not. *)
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

(* FROM THE CALLBACK OF THE BODY TO THE CALL ON THE HANDLER, IN ONE
   RUN, ON THE ARM OF AN EXCEPTION HANDLER THAT IS KEPT AND STAYS ONE:
   where the callback of the body's call of a first trace returned at
   a fuel, the handler of the first trace is an exception handler and
   the join's answer says that the continuation escapes: a second
   trace of that run on that arm, whole; what is said of its states;
   and the call on the handler returned the same answer at the same
   state, at that fuel. THE CALL ON THE HANDLER has the text's
   closure for an exception handler as its callback
   ([trace_exn_handler_call]). It is
   [to_kept_handler_same_run_statement]
   (SimplifyLetContToKeptHandlerTraceSpec.v) with: the handler IS an
   exception handler; the condition [escapes_at] more; the trace and
   the call of this arm; and without the premise [lifting_types_keep]
   (the function that it is of is not called on this arm). *)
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

(* THE SAME, ON THE ARM OF AN EXCEPTION HANDLER THAT IS KEPT AND IS
   DEMOTED: the join's answer says that the continuation does not
   escape. THE CALL ON THE HANDLER IS THAT OF A HANDLER THAT IS NO
   EXCEPTION HANDLER ([trace_handler_call] of
   SimplifyLetContToHandlerTraceSpec.v), at the record of this trace.
   It is [to_kept_handler_same_run_statement] with: the handler IS an
   exception handler; the condition [not_escapes_at] more; and the
   trace of this arm. *)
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
