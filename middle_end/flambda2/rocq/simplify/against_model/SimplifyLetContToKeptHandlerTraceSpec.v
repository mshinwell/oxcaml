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

(* CR mshinwell: the definition [kept_end_holds] says calls of the
   bodies of [prepare_dacc_for_handlers] and [simplify_handler] of
   Simplify_let_cont_expr.v (which begin at its lines 1921 and 2049)
   in the order of that text, each applied to fields of the record of
   the second trace or to a value that the definition names. ONE
   ARGUMENT IS WRITTEN OUT AS THAT TEXT BUILDS IT: the
   [Non_recursive] argument of [make_decisions], the argument types
   of the uses with those of the lifted parameters appended (its
   lines 2016 to 2017 and 2024 to 2025). That file follows
   middle_end/flambda2/simplify/simplify_let_cont_expr.ml (Git blob
   1e6776fc47b1065bac6f7441cda8d138509731a2), a file under the
   compiler's licence (LGPL-2.1 with the special exception on linking,
   the file LICENSE at the root of this repository). The head above
   is the MIT head of this folder. Which notice should this file
   carry: the donor's head, this one, or both with separately scoped
   notices? *)

(* THE WAY DOWN OF A [Let_cont] THAT IS NOT RECURSIVE, SECOND PART OF
   THE WALK ON THE ARM OF A HANDLER THAT IS KEPT: from the callback of
   the body's call of a first trace (SimplifyLetContToBodyTraceSpec.v)
   to the call of the simplifier on the handler, by the calls of the
   text, where the answer of the join does not say "a single
   inlinable use". Proved: SimplifyLetContToKeptHandlerTraceProofs.v.
   THE OTHER ARM (the handler is put at its one use) is
   SimplifyLetContToHandlerTraceSpec.v. Taken from that file by name:
   the head, the middle and the preparation of the second trace
   ([head_holds], [mid_holds], [prep_holds]), the record of the
   trace, the three conditions before the join, the two claims and
   the two keepings.

   WHAT IS STATED: one statement,
   [to_kept_handler_same_run_statement]. Where the text's own
   callback of the body's call of a first trace ([trace_callback]),
   called from a state with [ok] that comes after the state where
   the first trace ends and holds what the callback is called on,
   RETURNS at an execution fuel, and the handler of the first trace
   is not an exception handler: there is a second trace of that run
   on this arm, thirty-five computations of the text, each returning
   at that fuel from the state where the one before ended; and the
   call of the simplifier on the handler, with the text's own closure
   for its callback, returned at that fuel, from the state where the
   second trace ends, the same answer at the same state. ONE WAY; OF
   A NORMAL RETURN; AT ONE EXECUTION FUEL. Nothing is stated of a run
   that raises or that is out of fuel, and no converse.

   THE CALLBACK OF THE HANDLER'S CALL IS THAT OF THE OTHER ARM
   ([trace_handler_callback] of SimplifyLetContToHandlerTraceSpec.v:
   the text's closure of lines 2073 to 2085, given the closure of
   lines 2353 to 2398), at the record of this trace: so at the
   decisions that [make_decisions] answered and at the answer of the
   join of this arm. Rocq compares it with the call of the text, by
   conversion, at the last step of the proof.

   THE CONDITIONS THAT SELECT THE BRANCH. The first three are those
   of the other arm ([not_lifting_at], [uses_recorded_at],
   [sort_normal_at]; the head of that file says what each leaves
   out). Then:
   4. [not_single_inlinable_at]. After the five computations of a
      preparation: the answer of the declared call of the join (1946,
      1947) has [is_single_inlinable_use = false]. With 3 and 4 the
      text takes the arm of line 1994.
   5. THE HANDLER IS NOT AN EXCEPTION HANDLER, A PREMISE
      ([th_is_exn (bt_head tr) = false]: of what the declared
      [Continuation_handler.is_exn_handler] answered in the first
      trace). With it the text takes line 1998 and then the arm of
      line 2011, where it decides what to unbox. ON THE OTHER ARM
      THIS IS CONCLUDED; HERE IT IS ASSUMED. LEFT OUT: an exception
      handler that is kept (lines 1999 to 2004 and 2008 to 2010).
   Each of 1 to 4 is of the actual call of this run and says: where
   that call returns, it answers so. Of the branches left out nothing
   is stated.

   WHAT IS ASSUMED BESIDE THE CONDITIONS: the two claims about
   declared constructors and the two keepings of the other arm
   ([create_answers_record],
   [create_non_recursive_answers_constructor]; [enter_flow_keeps],
   [lifting_fold_keeps]), and ONE MORE KEEPING
   ([lifting_types_keep]): the text's
   [arg_types_by_use_id_for_lifting] (367), a fold over the uses, is
   taken whole and not walked. None is taken here from the list of
   record, and no instance of any is supplied.

   WHAT THE TRACE DOES NOT SAY. Of the answer of the join it says the
   one field of condition 4, and of
   [Unbox_continuation_params.make_decisions] that it returned a
   pair: each is a declared call, and what the join computes or what
   is decided to be unboxed is not said. NO READING IS TAKEN: nothing
   here is read as a term or an environment of the model.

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
  SimplifyLetContToHandlerTraceSpec.
(* The names of the states, last. *)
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
Local Abbreviation NRt := SimplifyPort.decl.Non_recursive_handler.t.
Local Abbreviation CUEt := SimplifyPort.decl.Continuation_uses_env.t.
Local Abbreviation CUt := SimplifyPort.decl.Continuation_uses.t.
Local Abbreviation ALCt := SimplifyPort.decl.Are_lifting_conts.t.
Local Abbreviation Ut := SimplifyPort.decl.One_continuation_use.t.
Local Abbreviation ATt :=
  SimplifyPort.decl.Continuation_uses.arg_types_by_use_id.
Local Abbreviation EPAt :=
  SimplifyPort.decl.Continuation_extra_params_and_args.t.
Local Abbreviation JRt := SimplifyPort.decl.Join_points.result.
Local Abbreviation TEt := SimplifyPort.decl.Flambda2_types.Typing_env.t.
Local Abbreviation CARt :=
  SimplifyPort.decl.Flambda2_types.Code_age_relation.t.
Local Abbreviation UDt :=
  SimplifyPort.decl.Unbox_continuation_params.Decisions.t.
Local Abbreviation dtu_type :=
  (SimplifyPort.decl.Simplify_common.down_to_up SEt).
Local Abbreviation k_type := (DAt -> SEt -> CUEt -> M (SEt * DAt)).

Local Abbreviation Tyt := SimplifyPort.decl.Flambda2_types.t.

(* ======================================================================== *)
(* 1. The second trace on the arm of a handler that is kept                 *)
(* ======================================================================== *)

(* THE END, ON THE ARM OF A HANDLER THAT IS NOT INLINED AT ONE USE:
   seventeen computations after a preparation, each run at the fuel of
   the trace from the state where the one before ended. The first is
   the declared call of the join, and its answer does NOT say "a
   single inlinable use". After the four that make the environment of
   the handler as the join answered it ([henv1]), THE TEXT DECIDES
   WHAT TO UNBOX: the types of the arguments that the lifting of
   continuations adds ([lt]; the function is taken whole), the types
   of the parameters in that environment ([ptypes]), and the declared
   [Unbox_continuation_params.make_decisions], whose answer is the
   environment of the handler and the decisions of the trace. The
   seven last are those of the inlined arm ([end_holds] of
   SimplifyLetContToHandlerTraceSpec.v). THE RECORD OF THE TRACE IS
   THAT OF THE INLINED ARM; its fields [ht_henv] and [ht_decisions]
   are here what [make_decisions] answered, and its fields [ht_alc]
   and [ht_dacc3] are not used. The lines are of
   Simplify_let_cont_expr.v of the Rocq text. *)
Definition kept_end_holds (tr : body_trace) (ht : handler_trace) : Prop :=
  let h1 := bt_head tr in
  let pp := ht_prep ht in
  let md := hp_mid pp in
  let hd := hm_head md in
  let n := hh_n hd in
  exists (henv1 : DEt) (lt : ATt) (tenv_h : TEt) (ptypes : list Tyt)
    (uc : ocaml_state),
    (* 1946, 1947 *)
    run (join_computation tr pp) n (hp_u18 pp)
    = Returned (ht_join ht) (ht_u19 ht)
    /\ JPd.is_single_inlinable_use (ht_join ht) = false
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
    (* 2016; the function is at 367 *)
    /\ run (LC.arg_types_by_use_id_for_lifting LCPd.empty (hm_use_list md))
         n (ht_u23 ht)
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
         (enter_flow_text (ht_dacc5 ht) (th_cont h1) false false
            (ht_all_params ht))
         n (ht_u33 ht)
       = Returned (ht_dacc_h ht) (ht_u34 ht).

(* A SECOND TRACE ON THAT ARM, WHOLE, after a first trace: the head,
   the middle and the preparation of the inlined arm, and the end
   above. *)
Definition kept_handler_trace_holds (St : states) (tr : body_trace)
    (ht : handler_trace) : Prop :=
  let pp := ht_prep ht in
  let md := hp_mid pp in
  let hd := hm_head md in
  head_start St tr hd
  /\ head_holds hd
  /\ mid_holds tr md
  /\ prep_holds tr pp
  /\ kept_end_holds tr ht.

(* ======================================================================== *)
(* 2. The premises                                                          *)
(* ======================================================================== *)

(* ONE MORE ASSUMED KEEPING, at the actual function of the text, taken
   whole and not walked: [arg_types_by_use_id_for_lifting] (367), a
   fold over the uses. *)
Definition lifting_types_keep (St : states) : Prop :=
  forall (callee_lifted_params : LCPt) (uses : list Ut),
    returns_keep St (callee_lifted_params, uses)
      (LC.arg_types_by_use_id_for_lifting callee_lifted_params uses).

(* A CONDITION THAT SELECTS ONE BRANCH OF THE RUN, in the place of the
   fourth of the inlined arm: after the five computations of a
   preparation, where the declared call of the join (1946, 1947)
   returns, its answer does not say "a single inlinable use". *)
Definition not_single_inlinable_at (tr : body_trace) (n : nat) (dacc0 : DAt)
    (se0 : SEt) (s0 : ocaml_state) : Prop :=
  forall (pp : handler_prep) (x : JRt) (s' : ocaml_state),
    head_from (hm_head (hp_mid pp)) n dacc0 se0 s0 ->
    head_holds (hm_head (hp_mid pp)) -> mid_holds tr (hp_mid pp) ->
    prep_holds tr pp ->
    run (join_computation tr pp) n (hp_u18 pp) = Returned x s' ->
    JPd.is_single_inlinable_use x = false.

(* ======================================================================== *)
(* 3. The statement                                                         *)
(* ======================================================================== *)

(* FROM THE CALLBACK OF THE BODY TO THE CALL ON THE HANDLER, IN ONE
   RUN, ON THE ARM OF A HANDLER THAT IS KEPT: where the callback of the
   body's call of a first trace returned at a fuel, and the handler
   of the first trace is not an exception handler: a second trace of
   that run on that arm, whole; what is said of its
   states; and the call on the handler returned the same answer at
   the same state, at that fuel. THE CALL ON THE HANDLER IS THAT OF
   THE INLINED ARM at the record of the trace ([trace_handler_call]):
   its callback is the text's closure at the decisions and the answer
   of the join of the trace. *)
Definition to_kept_handler_same_run_statement : Prop :=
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
    th_is_exn (bt_head tr) = false ->
    not_lifting_at n dacc0 s0 ->
    uses_recorded_at tr n dacc0 se0 s0 ->
    sort_normal_at tr n dacc0 se0 s0 ->
    not_single_inlinable_at tr n dacc0 se0 s0 ->
    ok St s0 ->
    stays St (bt_t26 tr) s0 ->
    held St s0 (dacc0, se0) ->
    run (trace_callback c f1 tr dacc0 se0) n s0 = Returned r s' ->
    exists ht : handler_trace,
      head_from (hm_head (hp_mid (ht_prep ht))) n dacc0 se0 s0
      /\ kept_handler_trace_holds St tr ht
      /\ handler_end_held St tr ht
      /\ run (handler_computation f1 (trace_handler_call c f1 tr ht)) n
           (ht_u34 ht)
         = Returned r s'.
