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

(* The theorem here, proved in SimplifyLetContToKeptHandlerTraceProofs.v,
   follows the way down of a [Let_cont] that is not recursive and whose
   handler is kept, from the callback that the first trace
   (SimplifyLetContToBodyTraceSpec.v) gives the call on the body, to the
   call of [simplify_expr] on the handler. On this arm the join's answer
   does not say "a single inlinable use" and the handler is not an
   exception handler. SimplifyLetContToHandlerTraceSpec.v has the arm where
   the handler is put at its one use, and
   SimplifyLetContToKeptExnHandlerTraceSpec.v the exception handler that is
   kept (lines 1999 to 2004 and 2008 to 2010). README.md explains the terms
   Rocq text of Simplify, declared function, [ok], [held], [stays] and walk,
   and says which join and which meet are meant. Line numbers are those of
   Simplify_let_cont_expr.v in the Rocq text.

   [to_kept_handler_same_run_statement]: if the callback, called from a
   state with [ok] that comes after the end of the first trace and holds
   its arguments, returns at the run fuel [n], there is a second trace of
   that run: thirty-five computations of the text, each returning at [n].
   The call of [simplify_expr] on the handler then returns from the end of
   the second trace the same answer at the same state. The theorem assumes
   four conditions that select the branch, that the handler is not an
   exception handler, two claims about declared constructors and three
   claims about the states after normal returns. The record of the trace,
   its first three parts, three conditions and four claims are those of
   SimplifyLetContToHandlerTraceSpec.v. *)

From Stdlib Require Import ZArith List.
From Simplify Require Import Port_monad Kit_laws.
Require Simplify.Simplify_expr Simplify.Simplify_let_cont_expr.
From Simplify.decl Require Are_lifting_conts Bound_parameters
  Continuation Continuation_extra_params_and_args Continuation_uses
  Continuation_uses_env Downwards_acc Downwards_env Flambda Flambda2_types
  Flow Join_points Lifted_constant_state Lifted_cont_params List
  Non_recursive_handler One_continuation_use Original_handlers
  Simplified_expr Simplify_common Unbox_continuation_params.
From SimplifyAgainstModel Require Import
  SimplifyLetContToBodyTraceSpec SimplifyLetContToHandlerTextCopy
  SimplifyLetContToHandlerTraceSpec.
(* The names of the states are imported last. *)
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
Local Abbreviation NRt := Simplify.decl.Non_recursive_handler.t.
Local Abbreviation CUEt := Simplify.decl.Continuation_uses_env.t.
Local Abbreviation CUt := Simplify.decl.Continuation_uses.t.
Local Abbreviation ALCt := Simplify.decl.Are_lifting_conts.t.
Local Abbreviation Ut := Simplify.decl.One_continuation_use.t.
Local Abbreviation ATt :=
  Simplify.decl.Continuation_uses.arg_types_by_use_id.
Local Abbreviation EPAt :=
  Simplify.decl.Continuation_extra_params_and_args.t.
Local Abbreviation JRt := Simplify.decl.Join_points.result.
Local Abbreviation TEt := Simplify.decl.Flambda2_types.Typing_env.t.
Local Abbreviation CARt :=
  Simplify.decl.Flambda2_types.Code_age_relation.t.
Local Abbreviation UDt :=
  Simplify.decl.Unbox_continuation_params.Decisions.t.
Local Abbreviation dtu_type :=
  (Simplify.decl.Simplify_common.down_to_up SEt).
Local Abbreviation k_type := (DAt -> SEt -> CUEt -> M (SEt * DAt)).

Local Abbreviation Tyt := Simplify.decl.Flambda2_types.t.

(* ======================================================================== *)
(* 1. The second trace on the arm of a handler that is kept                 *)
(* ======================================================================== *)

(* This is the end of a second trace on this arm: seventeen computations
   after a preparation, each at the fuel of the trace from the state where
   the one before ends. The first is the declared call of the join, whose
   answer does not say "a single inlinable use"; the next four make the
   handler's environment [henv1]. The text then decides what to unbox with
   the declared [make_decisions], given among others the types [lt] of the
   arguments that the lifting of continuations adds and the types [ptypes]
   of the parameters in [henv1]. The last seven computations are as in
   [end_holds] (SimplifyLetContToHandlerTraceSpec.v). The record is that of
   the other arm; here [ht_henv] and [ht_decisions] are what
   [make_decisions] answered, and [ht_alc] and [ht_dacc3] are not used. *)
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

(* A whole second trace on this arm, after the first trace [tr], has the
   head, the middle and the preparation of the other arm, and the end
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

(* The text's [arg_types_by_use_id_for_lifting] (line 367), a fold over the
   uses that the proof does not walk, satisfies [returns_keep]: from a state
   with [ok] that holds its inputs, where it returns, the state after has
   [ok], holds the answer and what the state before held, and comes after
   it. No statement of this folder gives this premise of a run of the
   compiler. *)
Definition lifting_types_keep (St : states) : Prop :=
  forall (callee_lifted_params : LCPt) (uses : list Ut),
    returns_keep St (callee_lifted_params, uses)
      (LC.arg_types_by_use_id_for_lifting callee_lifted_params uses).

(* With [sort_normal_at], this condition selects the arm of line 1994:
   after a head, a middle and a preparation from [n], [dacc0], [se0] and
   [s0], where the declared call of the join (lines 1946 and 1947) returns,
   its answer does not say "a single inlinable use". No statement of this
   folder gives this condition of a run of the compiler. *)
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

(* Here [tr] is the first trace, and [n] is the run fuel: the number given
   to [run], apart from the fuel [f1] given to [simplify_expr]. Each of the
   four conditions says what a call of this run answers where it returns.
   With [th_is_exn (bt_head tr) = false] the text takes line 1998 and then
   the arm of line 2011, where it decides what to unbox. The call on the
   handler is [trace_handler_call] (SimplifyLetContToHandlerTraceSpec.v) at
   the second trace: its callback is the text's closure of lines 2073 to
   2085, given that of lines 2353 to 2398, at the decisions and the join's
   answer of the second trace. *)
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
    (* CR-someday mshinwell: This premise and [not_single_inlinable_at]
       leave out runs where the handler is an exception handler that is kept
       and runs where the join's answer says "a single inlinable use". *)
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
