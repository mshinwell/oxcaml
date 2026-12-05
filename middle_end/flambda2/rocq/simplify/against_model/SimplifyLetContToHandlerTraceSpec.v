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

(* CR mshinwell: the four records of the second trace and the four
   definitions over them ([handler_head], [handler_mid],
   [handler_prep], [handler_trace]; [head_holds], [mid_holds],
   [prep_holds], [end_holds]) say calls of the bodies of
   [after_downwards_traversal_of_body], [simplify_handlers],
   [prepare_dacc_for_handlers] and [simplify_handler] of
   Simplify_let_cont_expr.v (which begin at its lines 2461, 2257, 1921
   and 2049) in the order of that text, each applied to fields of the
   records; three sub-expressions of that text are written out
   (section 1). That file follows
   middle_end/flambda2/simplify/simplify_let_cont_expr.ml (Git blob
   1e6776fc47b1065bac6f7441cda8d138509731a2), a file under the
   compiler's licence (LGPL-2.1 with the special exception on linking,
   the file LICENSE at the root of this repository). The head above
   is the MIT head of this folder. Which notice should this file
   carry: the donor's head, this one, or both with separately scoped
   notices? *)

(* The theorem here, proved in SimplifyLetContToHandlerTraceProofs.v,
   follows the way down of a [Let_cont] that is not recursive, from the
   callback that the first trace (SimplifyLetContToBodyTraceSpec.v) gives
   the call on the body, to the call of [simplify_expr] on the handler.
   README.md explains the terms Rocq text of Simplify, declared function,
   [ok], [held], [stays] and walk, and says which join and which meet are
   meant. Line numbers are those of Simplify_let_cont_expr.v in the Rocq
   text. The run fuel is the number [n] given to [run]; it is apart from
   the fuel given to [simplify_expr].

   [to_handler_same_run_statement]: if the callback ([trace_callback]),
   called from a state with [ok] that comes after the end of the first
   trace and holds its arguments, returns at the run fuel [n], there is a
   second trace of that run: thirty-four computations of the text, each
   returning at [n], the first from the state where the callback is called
   and each other from the state where the one before ends. The handler
   is not an exception handler, and the call of [simplify_expr] on the
   handler, with the text's own callback, returns from the end of the
   second trace the same answer at the same state.

   The theorem assumes four conditions on the calls of this run, each of
   which selects one branch of the text, two claims about declared
   constructors, and two claims about the states after normal returns. *)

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
  SimplifyLetContToBodyTraceSpec SimplifyLetContToHandlerTextCopy.
(* The names of the states are imported last. *)
From SimplifyAgainstModel Require Import SimplifyStatesSpec
  SimplifyCodesDecl SimplifyReachedSpec SimplifyTextCallsSpec.
Import ListNotations.

Module LC := Simplify.Simplify_let_cont_expr.
Module DAd := Simplify.decl.Downwards_acc.
Module DEd := Simplify.decl.Downwards_env.
Module CUEd := Simplify.decl.Continuation_uses_env.
Module CUd := Simplify.decl.Continuation_uses.
Module ALC := Simplify.decl.Are_lifting_conts.
Module Kd := Simplify.decl.Continuation.
Module BPd := Simplify.decl.Bound_parameters.
Module LCPd := Simplify.decl.Lifted_cont_params.
Module LCSd := Simplify.decl.Lifted_constant_state.
Module EPAd := Simplify.decl.Continuation_extra_params_and_args.
Module OCU := Simplify.decl.One_continuation_use.
Module JPd := Simplify.decl.Join_points.
Module TEd := Simplify.decl.Flambda2_types.Typing_env.
Module NRHd := Simplify.decl.Non_recursive_handler.
Module OHd := Simplify.decl.Original_handlers.
Module UCP := Simplify.decl.Unbox_continuation_params.
Module FAd := Simplify.decl.Flow.Acc.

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

(* ======================================================================== *)
(* 1. Three short sub-expressions of the text, typed here                   *)
(* ======================================================================== *)

(* The four longer sub-expressions ([at_unit_toplevel_text],
   [lifting_step_text], [handler_k_text], [handler_cb_text]) are in
   SimplifyLetContToHandlerTextCopy.v. The three below are short and
   written by hand; Rocq checks them against the text by conversion too. *)

(* The marking of a cold handler (line 2339). *)
Definition mark_cold_text (is_cold : bool) (denv : DEt) : M DEt :=
  if is_cold then DEd.mark_as_cold denv else ret denv.

(* The accumulator once it enters the continuation, as in
   [simplify_handler] (lines 2067 to 2070): [DA.map_flow_acc] with the
   declared [Flow.Acc.enter_continuation] applied to four arguments. *)
Definition enter_flow_text (dacc : DAt) (cont : Kc)
    (is_recursive is_exn_handler : bool) (params : BPs) : M DAt :=
  DAd.map_flow_acc dacc
    (FAd.enter_continuation cont is_recursive is_exn_handler params).

(* The fold of [extra_params_and_args_for_lifting] over the uses (lines
   349 to 364), with the function that the text gives it. *)
Definition lifting_fold_text (callee_lifted_params : LCPt) (epa : EPAt)
    (uses : list Ut) : M EPAt :=
  Simplify.decl.List.fold_left (lifting_step_text callee_lifted_params)
    epa uses.

(* ======================================================================== *)
(* 2. The second trace                                                      *)
(* ======================================================================== *)

(* The handler that the first trace makes: the record of the arguments of
   the declared [Non_recursive_handler.create] there (lines 312 to 315). *)
Definition handler_original (h : trace_head) : NRt :=
  {| NRHd.cont := th_cont h;
     NRHd.params := th_params h;
     NRHd.lifted_params := LCPd.empty;
     NRHd.handler := th_hexpr h;
     NRHd.is_exn_handler := th_is_exn h;
     NRHd.can_be_lifted := th_lc_can_be_lifted h;
     NRHd.is_cold := th_is_cold h |}.

(* The values and states of one run of the second trace, in four records.
   The head: the run fuel, the arguments of the callback and the state
   where it is called, then what the first four computations answer and
   the state where each ends. *)
Record handler_head : Type := {
  hh_n : nat;
  hh_dacc0 : DAt;
  hh_se0 : SEt;
  hh_s0 : ocaml_state;
  (* [after_downwards_traversal_of_body] *)
  hh_alc : ALCt;
  hh_u1 : ocaml_state;
  (* [simplify_handlers] *)
  hh_dacc1 : DAt;
  hh_consts : LCSt;
  hh_u2 : ocaml_state;
  hh_cue : CUEt;
  hh_u3 : ocaml_state;
  hh_previous : ALCt;
  hh_u4 : ocaml_state
}.

(* The middle: a head, then what the next nine computations answer, up to
   the list of uses. *)
Record handler_mid : Type := {
  hm_head : handler_head;
  hm_uses : CUt;
  hm_u5 : ocaml_state;
  hm_alc : ALCt;
  hm_u6 : ocaml_state;
  hm_dacc2 : DAt;
  hm_u7 : ocaml_state;
  hm_toplevel : bool;
  hm_u8 : ocaml_state;
  hm_denv1 : DEt;
  hm_u9 : ocaml_state;
  hm_denv2 : DEt;
  hm_u10 : ocaml_state;
  hm_cold : bool;
  hm_u11 : ocaml_state;
  hm_arg_types : ATt;
  hm_u12 : ocaml_state;
  hm_use_list : list Ut;
  hm_u13 : ocaml_state
}.

(* The preparation: a middle, a structural fuel ([prep_holds] says which),
   then what the next five computations answer, from the sort up to the
   call of the join. *)
Record handler_prep : Type := {
  hp_mid : handler_mid;
  hp_f4 : fuel;
  hp_u14 : ocaml_state;
  (* [prepare_dacc_for_handlers] *)
  hp_env_at_fork : DEt;
  hp_u15 : ocaml_state;
  hp_lifted_epa : EPAt;
  hp_u16 : ocaml_state;
  hp_lifted_bp : BPs;
  hp_u17 : ocaml_state;
  hp_params_incl : BPs;
  hp_u18 : ocaml_state
}.

(* The whole trace: a preparation, then what the last sixteen
   computations answer, from the join to the accumulator of the handler. *)
Record handler_trace : Type := {
  ht_prep : handler_prep;
  ht_join : JRt;
  ht_u19 : ocaml_state;
  ht_tenv : TEt;
  ht_u20 : ocaml_state;
  ht_car : CARt;
  ht_u21 : ocaml_state;
  ht_henv0 : DEt;
  ht_u22 : ocaml_state;
  ht_henv : DEt;
  ht_u23 : ocaml_state;
  ht_alc : ALCt;
  ht_u24 : ocaml_state;
  ht_dacc3 : DAt;
  ht_u25 : ocaml_state;
  ht_decisions : UDt;
  ht_u26 : ocaml_state;
  ht_dacc4 : DAt;
  ht_u27 : ocaml_state;
  (* [simplify_handler] *)
  ht_tenv2 : TEt;
  ht_u28 : ocaml_state;
  ht_u29 : ocaml_state;
  ht_cue4 : CUEt;
  ht_u30 : ocaml_state;
  ht_cue_reset : CUEt;
  ht_u31 : ocaml_state;
  ht_dacc5 : DAt;
  ht_u32 : ocaml_state;
  ht_all_params : BPs;
  ht_u33 : ocaml_state;
  ht_dacc_h : DAt;
  ht_u34 : ocaml_state
}.

(* An answer of [DA.are_lifting_conts] other than [Lifting_out_of]. *)
Definition not_lifting_out (x : ALCt) : Prop :=
  match x with
  | ALC.Lifting_out_of _ => False
  | _ => True
  end.

(* A head starts at a run fuel, on an accumulator and a simplified body,
   from a state. *)
Definition head_from (hd : handler_head) (n : nat) (dacc0 : DAt)
    (se0 : SEt) (s0 : ocaml_state) : Prop :=
  hh_n hd = n /\ hh_dacc0 hd = dacc0 /\ hh_se0 hd = se0 /\ hh_s0 hd = s0.

(* Where a second trace starts after a first trace [tr]: the state where
   the callback is called has [ok], comes after the state where [tr] ends
   and holds the arguments of the callback. *)
Definition head_start (St : states) (tr : body_trace) (hd : handler_head)
    : Prop :=
  ok St (hh_s0 hd)
  /\ stays St (bt_t26 tr) (hh_s0 hd)
  /\ held St (hh_s0 hd) (hh_dacc0 hd, hh_se0 hd).

(* The head: four computations, each run at the fuel of the trace from the
   state where the one before ends. The first does not answer
   [Lifting_out_of]. *)
Definition head_holds (hd : handler_head) : Prop :=
  let n := hh_n hd in
  (* 2470 *)
  run (DAd.are_lifting_conts (hh_dacc0 hd)) n (hh_s0 hd)
  = Returned (hh_alc hd) (hh_u1 hd)
  /\ not_lifting_out (hh_alc hd)
  (* 2267 to 2269 *)
  /\ run (DAd.get_and_clear_lifted_constants (hh_dacc0 hd)) n (hh_u1 hd)
     = Returned (hh_dacc1 hd, hh_consts hd) (hh_u2 hd)
  (* 2271 *)
  /\ run (DAd.continuation_uses_env (hh_dacc1 hd)) n (hh_u2 hd)
     = Returned (hh_cue hd) (hh_u3 hd)
  (* 2273 *)
  /\ run (DAd.are_lifting_conts (hh_dacc1 hd)) n (hh_u3 hd)
     = Returned (hh_previous hd) (hh_u4 hd).

(* The middle: nine computations. The first answers a record of uses, not
   [None]. *)
Definition mid_holds (tr : body_trace) (md : handler_mid) : Prop :=
  let h1 := bt_head tr in
  let hd := hm_head md in
  let n := hh_n hd in
  (* 2288 to 2291 *)
  run (CUEd.get_continuation_uses (hh_cue hd) (th_cont h1)) n (hh_u4 hd)
  = Returned (Some (hm_uses md)) (hm_u5 md)
  (* 2315 to 2317 *)
  /\ run
       (ALC.think_about_lifting_out_of (th_is_exn h1) (th_cont h1)
          (hm_uses md))
       n (hm_u5 md)
     = Returned (hm_alc md) (hm_u6 md)
  (* 2318 *)
  /\ run (DAd.with_are_lifting_conts (hh_dacc1 hd) (hm_alc md)) n (hm_u6 md)
     = Returned (hm_dacc2 md) (hm_u7 md)
  (* 2328 to 2336 *)
  /\ run
       (at_unit_toplevel_text (th_denv_join h1) (th_is_exn h1) (th_cont h1)
          (hh_cue hd))
       n (hm_u7 md)
     = Returned (hm_toplevel md) (hm_u8 md)
  (* 2338 *)
  /\ run
       (DEd.set_at_unit_toplevel_state (th_denv_join h1) (hm_toplevel md))
       n (hm_u8 md)
     = Returned (hm_denv1 md) (hm_u9 md)
  (* 2339 *)
  /\ run (mark_cold_text (th_is_cold h1) (hm_denv1 md)) n (hm_u9 md)
     = Returned (hm_denv2 md) (hm_u10 md)
  (* 2340 *)
  /\ run (DEd.is_cold (hm_denv2 md)) n (hm_u10 md)
     = Returned (hm_cold md) (hm_u11 md)
  (* 2343 *)
  /\ run (CUd.get_arg_types_by_use_id (hm_uses md)) n (hm_u11 md)
     = Returned (hm_arg_types md) (hm_u12 md)
  (* 2344 *)
  /\ run (CUd.get_uses (hm_uses md)) n (hm_u12 md)
     = Returned (hm_use_list md) (hm_u13 md).

(* The preparation: five computations. The first answers the sort
   [Normal_or_exn]. The structural fuel of the callback, the run fuel of
   the first trace, is [hp_f4] and three units more:
   [after_downwards_traversal_of_body] and [simplify_handlers] each spend
   one, and [prepare_dacc_for_handlers] and [simplify_handler] are each
   given what [simplify_handlers] has left and each spend one unit of it. *)
Definition prep_holds (tr : body_trace) (pp : handler_prep) : Prop :=
  let h1 := bt_head tr in
  let md := hp_mid pp in
  let hd := hm_head md in
  let n := hh_n hd in
  fuel_of_nat (th_n h1) = More (More (More (hp_f4 pp)))
  (* 2345 *)
  /\ run (Kd.sort (th_cont h1)) n (hm_u13 md)
     = Returned Kd.Sort.Normal_or_exn (hp_u14 pp)
  (* 1935 *)
  /\ run (DEd.enter_continuation_handler LCPd.empty (hm_denv2 md)) n
       (hp_u14 pp)
     = Returned (hp_env_at_fork pp) (hp_u15 pp)
  (* 1936 to 1938; the function is at 342 *)
  /\ run
       (LC.extra_params_and_args_for_lifting LCPd.empty (hm_use_list md))
       n (hp_u15 pp)
     = Returned (hp_lifted_epa pp) (hp_u16 pp)
  (* 1940 *)
  /\ run (LCPd.bound_parameters LCPd.empty) n (hp_u16 pp)
     = Returned (hp_lifted_bp pp) (hp_u17 pp)
  (* 1941 *)
  /\ run (BPd.append (th_params h1) (hp_lifted_bp pp)) n (hp_u17 pp)
     = Returned (hp_params_incl pp) (hp_u18 pp).

(* The declared call of the join in a preparation (lines 1946 and 1947). *)
Definition join_computation (tr : body_trace) (pp : handler_prep) : M JRt :=
  JPd.compute_handler_env None None (hm_use_list (hp_mid pp)) false
    (hp_env_at_fork pp) (hh_consts (hm_head (hp_mid pp)))
    (th_params (bt_head tr)) (hp_lifted_epa pp).

(* The end: sixteen computations. The first is the declared call of the
   join, and [is_single_inlinable_use] holds of its answer. *)
Definition end_holds (tr : body_trace) (ht : handler_trace) : Prop :=
  let h1 := bt_head tr in
  let pp := ht_prep ht in
  let md := hp_mid pp in
  let hd := hm_head md in
  let n := hh_n hd in
  (* 1946, 1947 *)
  run (join_computation tr pp) n (hp_u18 pp)
  = Returned (ht_join ht) (ht_u19 ht)
  /\ JPd.is_single_inlinable_use (ht_join ht) = true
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
  (* 1985 to 1988 *)
  /\ run (ALC.no_lifting ALC.In_inlinable_continuation) n (ht_u23 ht)
     = Returned (ht_alc ht) (ht_u24 ht)
  (* 1989 *)
  /\ run (DAd.with_are_lifting_conts (hm_dacc2 md) (ht_alc ht)) n (ht_u24 ht)
     = Returned (ht_dacc3 ht) (ht_u25 ht)
  (* 1991, with 1961 to 1965 *)
  /\ run (UCP.make_do_not_unbox_decisions (hp_params_incl pp)) n (ht_u25 ht)
     = Returned (ht_decisions ht) (ht_u26 ht)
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

(* A whole second trace after a first trace [tr]. *)
Definition handler_trace_holds (St : states) (tr : body_trace)
    (ht : handler_trace) : Prop :=
  let pp := ht_prep ht in
  let md := hp_mid pp in
  let hd := hm_head md in
  head_start St tr hd
  /\ head_holds hd
  /\ mid_holds tr md
  /\ prep_holds tr pp
  /\ end_holds tr ht.

(* ======================================================================== *)
(* 3. The call on the handler, of the text                                  *)
(* ======================================================================== *)

(* The call on the handler, as in the text: the state, the accumulator,
   the handler and the callback. *)
Record handler_text_call : Type := {
  htc_s : ocaml_state;
  htc_dacc : DAt;
  htc_handler : FlE;
  htc_cb : dtu_type
}.

(* The text's own closures at the values of the two traces: the function
   that [simplify_handlers] gives [simplify_handler] (lines 2353 to 2398),
   at the fuel of [simplify_handlers] less the unit it spends, and the
   callback of the call on the handler (lines 2073 to 2085). *)
Definition trace_k (c : lc_call) (f1 : fuel) (tr : body_trace)
    (ht : handler_trace) : k_type :=
  let h1 := bt_head tr in
  let pp := ht_prep ht in
  let md := hp_mid pp in
  let hd := hm_head md in
  handler_k_text (More (hp_f4 pp))
    (Simplify.Simplify_expr.simplify_expr f1)
    (en_dtu c) (th_denv_join h1) (trace_data tr) (hh_se0 hd) (hh_dacc1 hd)
    (hh_consts hd) (hh_cue hd) (hh_previous hd) (handler_original h1)
    (th_cont h1) (th_params h1) LCPd.empty (hm_toplevel md) (hm_cold md)
    (ht_decisions ht) false (JPd.extra_params_and_args (ht_join ht)).

Definition trace_handler_callback (c : lc_call) (f1 : fuel)
    (tr : body_trace) (ht : handler_trace) : dtu_type :=
  handler_cb_text (th_cont (bt_head tr)) false (trace_k c f1 tr ht).

(* The call on the handler at the end of a second trace. *)
Definition trace_handler_call (c : lc_call) (f1 : fuel) (tr : body_trace)
    (ht : handler_trace) : handler_text_call :=
  {| htc_s := ht_u34 ht; htc_dacc := ht_dacc_h ht;
     htc_handler := th_hexpr (bt_head tr);
     htc_cb := trace_handler_callback c f1 tr ht |}.

(* The computation of a call on the handler. *)
Definition handler_computation (f1 : fuel) (h : handler_text_call)
    : M (SEt * DAt) :=
  Simplify.Simplify_expr.simplify_expr f1 (htc_dacc h) (htc_handler h)
    (htc_cb h).

(* The states of a second trace: the state where it ends has [ok], comes
   after the state where it starts and holds the accumulator of the
   handler and the handler; the state of the declared call of the join has
   [ok] and holds the arguments of that call. *)
Definition handler_end_held (St : states) (tr : body_trace)
    (ht : handler_trace) : Prop :=
  let pp := ht_prep ht in
  let md := hp_mid pp in
  ok St (ht_u34 ht)
  /\ stays St (hh_s0 (hm_head md)) (ht_u34 ht)
  /\ held St (ht_u34 ht) (ht_dacc_h ht, th_hexpr (bt_head tr))
  /\ ok St (hp_u18 pp)
  /\ held St (hp_u18 pp)
       (hm_use_list md, hp_env_at_fork pp, hh_consts (hm_head md),
        th_params (bt_head tr), hp_lifted_epa pp).

(* ======================================================================== *)
(* 4. The premises                                                          *)
(* ======================================================================== *)

(* Where [m] returns from a state with [ok] that holds [y], the state
   after has [ok], holds the answer, holds what the state before held
   ([grows]) and comes after it. *)
Definition returns_keep (St : states) {Y A : Type} {CY : dcoded Y}
    {CA : dcoded A} (y : Y) (m : M A) : Prop :=
  forall (n : nat) (s : ocaml_state) (a : A) (s1 : ocaml_state),
    ok St s -> held St s y -> run m n s = Returned a s1 ->
    ok St s1 /\ held St s1 a /\ grows St s s1 /\ stays St s s1.

(* On a normal return, [enter_flow_text] satisfies [returns_keep]. No
   statement of this folder gives this premise, or any other premise of this
   section, of a run of the compiler. *)
Definition enter_flow_keeps (St : states) : Prop :=
  forall (dacc : DAt) (cont : Kc) (is_recursive is_exn_handler : bool)
    (params : BPs),
    returns_keep St (dacc, cont, params)
      (enter_flow_text dacc cont is_recursive is_exn_handler params).

(* The same premise for the whole fold over the uses, including the
   [List.map] at line 361. *)
Definition lifting_fold_keeps (St : states) : Prop :=
  forall (callee_lifted_params : LCPt) (epa : EPAt) (uses : list Ut),
    returns_keep St (callee_lifted_params, epa, uses)
      (lifting_fold_text callee_lifted_params epa uses).

(* If [Non_recursive_handler.create] returns at its call in the first
   trace (lines 312 to 315), it answers the record of its arguments. The
   text takes that record apart at lines 2279 to 2286. *)
Definition create_answers_record (tr : body_trace) : Prop :=
  let h := bt_head tr in
  forall (x : NRt) (s' : ocaml_state),
    run
      (NRHd.create (th_cont h) (th_params h) LCPd.empty (th_hexpr h)
         (th_is_exn h) (th_lc_can_be_lifted h) (th_is_cold h))
      (th_n h) (th_t5 h)
    = Returned x s' ->
    x = handler_original h.

(* If [Original_handlers.create_non_recursive] returns at its call in the
   first trace (lines 2735 and 2736), it answers [Non_recursive] of its
   argument. The match at lines 2274 and 2275 then takes that arm, not the
   recursive arm at line 2400. *)
Definition create_non_recursive_answers_constructor (tr : body_trace)
    : Prop :=
  let h := bt_head tr in
  forall (x : OHd.t) (s' : ocaml_state),
    run (OHd.create_non_recursive (th_nrh h)) (th_n h) (th_t6 h)
    = Returned x s' ->
    x = OHd.Non_recursive (th_nrh h).

(* Four conditions, each of which selects one branch of the text. Each is
   about the run of the callback at the run fuel [n], on [dacc0] and
   [se0], from the state [s0]. *)

(* 1. Where the declared [DA.are_lifting_conts] (line 2470) returns, it
   does not answer [Lifting_out_of]. *)
Definition not_lifting_at (n : nat) (dacc0 : DAt) (s0 : ocaml_state)
    : Prop :=
  forall (x : ALCt) (s' : ocaml_state),
    run (DAd.are_lifting_conts dacc0) n s0 = Returned x s' ->
    not_lifting_out x.

(* 2. After the four computations of a head that starts at [n], on [dacc0]
   and [se0], from [s0], where the declared [get_continuation_uses] (lines
   2288 to 2291) returns, it does not answer [None]. *)
Definition uses_recorded_at (tr : body_trace) (n : nat) (dacc0 : DAt)
    (se0 : SEt) (s0 : ocaml_state) : Prop :=
  forall (hd : handler_head) (x : option CUt) (s' : ocaml_state),
    head_from hd n dacc0 se0 s0 -> head_holds hd ->
    run (CUEd.get_continuation_uses (hh_cue hd) (th_cont (bt_head tr))) n
      (hh_u4 hd)
    = Returned x s' ->
    x <> None.

(* 3. After the nine computations of a middle, where the declared
   [Continuation.sort] (line 2345) returns, it answers [Normal_or_exn]. *)
Definition sort_normal_at (tr : body_trace) (n : nat) (dacc0 : DAt)
    (se0 : SEt) (s0 : ocaml_state) : Prop :=
  forall (md : handler_mid) (x : Kd.Sort.t) (s' : ocaml_state),
    head_from (hm_head md) n dacc0 se0 s0 -> head_holds (hm_head md) ->
    mid_holds tr md ->
    run (Kd.sort (th_cont (bt_head tr))) n (hm_u13 md) = Returned x s' ->
    x = Kd.Sort.Normal_or_exn.

(* 4. After the five computations of a preparation, where the declared
   call of the join (lines 1946 and 1947) returns, its answer satisfies
   [is_single_inlinable_use]. *)
Definition single_inlinable_at (tr : body_trace) (n : nat) (dacc0 : DAt)
    (se0 : SEt) (s0 : ocaml_state) : Prop :=
  forall (pp : handler_prep) (x : JRt) (s' : ocaml_state),
    head_from (hm_head (hp_mid pp)) n dacc0 se0 s0 ->
    head_holds (hm_head (hp_mid pp)) -> mid_holds tr (hp_mid pp) ->
    prep_holds tr pp ->
    run (join_computation tr pp) n (hp_u18 pp) = Returned x s' ->
    JPd.is_single_inlinable_use x = true.

(* ======================================================================== *)
(* 5. The statement                                                         *)
(* ======================================================================== *)

(* From the callback of the body to the call on the handler, in one run.
   Line 1971 matches on the sort and the join's [is_single_inlinable_use].
   For [Normal_or_exn] and true (line 1973), an exception handler reaches
   the fatal error at lines 1975 to 1979, which does not return
   (Kit_laws.v); so in a run that returns, the handler is not one. *)
Definition to_handler_same_run_statement : Prop :=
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
    (* CR-someday mshinwell: these four premises leave out the branches
       where [DA.are_lifting_conts] answers [Lifting_out_of] (lines 2472 to
       2500), where [get_continuation_uses] answers [None] (lines 2293 to
       2312), where the sort is not [Normal_or_exn], and where
       [is_single_inlinable_use] is false (lines 1994 to 2029). *)
    not_lifting_at n dacc0 s0 ->
    uses_recorded_at tr n dacc0 se0 s0 ->
    sort_normal_at tr n dacc0 se0 s0 ->
    single_inlinable_at tr n dacc0 se0 s0 ->
    ok St s0 ->
    stays St (bt_t26 tr) s0 ->
    held St s0 (dacc0, se0) ->
    run (trace_callback c f1 tr dacc0 se0) n s0 = Returned r s' ->
    exists ht : handler_trace,
      head_from (hm_head (hp_mid (ht_prep ht))) n dacc0 se0 s0
      /\ handler_trace_holds St tr ht
      /\ handler_end_held St tr ht
      /\ th_is_exn (bt_head tr) = false
      /\ run (handler_computation f1 (trace_handler_call c f1 tr ht)) n
           (ht_u34 ht)
         = Returned r s'.
