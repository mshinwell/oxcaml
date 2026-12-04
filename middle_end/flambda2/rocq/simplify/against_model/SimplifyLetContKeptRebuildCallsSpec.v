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

(* CR mshinwell: the six definitions [entry_prefix_station],
   [handler_stays_at], [kept_entry_station], [leaves_handler_test],
   [let_cont_made_at] and [kept_end_station] say calls of the bodies
   of [rebuild_single_non_recursive_handler], [prepare_to_rebuild_body]
   and [rebuild_let_cont_] of Simplify_let_cont_expr.v (which begin
   at its lines 946, 810 and 642) in the order of that text, each
   applied to the values that the calls before it answered. FIVE
   SUB-EXPRESSIONS OF THAT TEXT ARE WRITTEN OUT inside them: the
   function given to [Bound_parameters.filter], the mark of a cold
   handler, the function given to [UA.map_uenv], the tuple of the
   known handler given to [UE.add_non_inlinable_continuation], and
   the whole test of lines 715 to 731, which is the body of
   [leaves_handler_test]. That file follows
   middle_end/flambda2/simplify/simplify_let_cont_expr.ml (Git blob
   1e6776fc47b1065bac6f7441cda8d138509731a2), a file under the
   compiler's licence (LGPL-2.1 with the special exception on linking,
   the file LICENSE at the root of this repository). The head above
   is the MIT head of this folder. Which notice should this file
   carry: the donor's head, this one, or both with separately scoped
   notices? *)

(* This file states [rebuild_let_cont_kept_calls_statement], proved in
   SimplifyLetContKeptRebuildCallsProofs.v: the calls of the Rocq text of
   Simplify on the way up of a [Let_cont] of one handler that is not
   recursive, is not an exception handler and is not marked "a single
   inlinable use" ([one_kept_handler]), on the branch that enters the
   handler as not inlinable and makes the [Let_cont] by a call of
   [create_non_recursive_let_cont']. SimplifyLetContRebuildCallsSpec.v
   states the case of a handler with the mark. README.md explains the
   terms Rocq text of Simplify, the way up and fuel.

   If [rebuild_expr] returns on such an expression, its fuel [f] is at
   least two units, and these calls return in turn:
   1. those of [handler_station], then [rebuild_expr] on the handler with
      a callback; that call returns the whole run's answer and final state;
   2. wherever the callback returns, those of [entry_prefix_station]; if
      the handler stays ([handler_stays_at]), those of [kept_entry_station],
      then [rebuild_expr] on the rest with a second callback; that call
      returns the first callback's answer and final state;
   3. wherever the second callback returns and the [Let_cont] is made
      ([let_cont_made_at]), those of [kept_end_station], then the call of
      [after_rebuild], which returns that callback's answer and final state.
   The theorem assumes [simplified_eliminator] (SimplifyExprFormsSpec.v) and
   the claims [let_cont_eliminators] and [rebuild_let_cont_text], which with
   [handler_station] are in SimplifyLetContRebuildCallsSpec.v. Line numbers
   are of Simplify_let_cont_expr.v. *)

From Stdlib Require Import ZArith List.
From Simplify Require Import Port_monad Kit_laws.
Require Simplify.Simplify_expr Simplify.Simplify_let_cont_expr.
From Simplify.decl Require Apply_cont_rewrite Apply_cont_rewrite_id
  Are_rebuilding_terms Bound_parameter Bound_parameters Continuation
  Continuation_extra_params_and_args Cost_metrics Flambda Name_occurrences
  Num_occurrences Option Or_unknown Rebuilt_expr Simplified_expr
  Simplify_common Simplify_let_cont_expr Upwards_acc Upwards_env.
From SimplifyAgainstModel Require Import SimplifyExprFormsSpec
  SimplifyLetContRebuildCallsSpec.
Import ListNotations.

Module ACx := Simplify.decl.Flambda.Apply_cont.

Local Abbreviation SEt := Simplify.decl.Simplified_expr.t.
Local Abbreviation UAt := Simplify.decl.Upwards_acc.t.
Local Abbreviation UEt := Simplify.decl.Upwards_env.t.
Local Abbreviation REt := Simplify.decl.Rebuilt_expr.t.
Local Abbreviation NOt := Simplify.decl.Name_occurrences.t.
Local Abbreviation CMt := Simplify.decl.Cost_metrics.t.
Local Abbreviation Kc := Simplify.decl.Continuation.t.
Local Abbreviation BPs := Simplify.decl.Bound_parameters.t.
Local Abbreviation EPAt :=
  Simplify.decl.Continuation_extra_params_and_args.t.
Local Abbreviation RIDs := Simplify.decl.Apply_cont_rewrite_id.Set_.t.
Local Abbreviation CHt := Simplify.decl.Rebuilt_expr.Continuation_handler.t.
Local Abbreviation ar_type := Simplify.decl.Simplify_common.after_rebuild.

(* ======================================================================== *)
(* 1. The stations of the handler's callback                                *)
(* ======================================================================== *)

(* The first twenty calls of [body_station], which the handler's callback
   makes on [re_h] and [uacc_h] up to the decision on the handler, return
   in turn, each run at the fuel [m] from the state where the one before
   ends. They make and enter the rewrite of the continuation, which keeps
   the parameters [used]. Lines 973 to 1049. *)
Definition entry_prefix_station (cont : Kc) (at_unit_toplevel : bool)
    (rewrite_ids : RIDs) (is_cold0 : bool) (params : BPs) (epa : EPAt)
    (re_h : REt) (uacc_h : UAt) (m : nat) (w0 : ocaml_state)
    (rewrite : ACRu.t) (used : BPs) (handler3 : REt) (is_cold : bool)
    (cost : CMt) (ch : CHt) (free_names2 : NOt) (uacc5 : UAt) (uenv : UEt)
    (w20 : ocaml_state) : Prop :=
  exists handler1 uacc3 free_names w1 epa1 w2 epa2 w3 epa3 w4 removed w5
    required w6 w7 inv w8 w9 unused w10 phantom w11 handler2 uacc4 w12 fnh
    w13 w14 w15 art w16 w17 w18 w19,
    run (LCu.add_lets_around_handler cont at_unit_toplevel uacc_h re_h) m w0
    = Returned (T4 handler1 uacc3 free_names cost) w1
    /\ run
         (LCu.extra_params_for_continuation_param_aliases cont uacc3
            rewrite_ids)
         m w1
       = Returned epa1 w2
    /\ run (EPAu.concat epa1 epa) m w2 = Returned epa2 w3
    /\ run (LCu.add_extra_params_for_mutable_unboxing cont uacc3 epa2) m w3
       = Returned epa3 w4
    /\ run (LCu.get_removed_aliased_params uacc3 cont) m w4
       = Returned removed w5
    /\ run (UAu.required_names uacc3) m w5 = Returned required w6
    /\ run
         (ACRu.create params epa3
            (LCu.decide_param_usage_non_recursive free_names required removed
               None))
         m w6
       = Returned rewrite w7
    /\ run (ACRu.get_used_params rewrite) m w7 = Returned (inv, used) w8
    /\ run (BPsu.is_empty inv) m w8 = Returned true w9
    /\ run (ACRu.get_unused_params rewrite) m w9 = Returned unused w10
    /\ run
         (BPsu.filter
            (fun param =>
               let! tmp2 := BPu.var param in
               NOu.mem_var free_names tmp2)
            unused)
         m w10
       = Returned phantom w11
    /\ run (LCu.add_phantom_params_bindings uacc3 handler1 phantom) m w11
       = Returned (handler2, uacc4) w12
    /\ run (LCu.remove_params phantom free_names) m w12 = Returned fnh w13
    /\ run (if is_cold0 then REu.mark_as_cold handler2 else ret handler2) m
         w13
       = Returned handler3 w14
    /\ run (REu.is_cold handler3) m w14 = Returned is_cold w15
    /\ run (UAu.are_rebuilding_terms uacc4) m w15 = Returned art w16
    /\ run
         (REu.Continuation_handler.create art used handler3 fnh false
            is_cold)
         m w16
       = Returned ch w17
    /\ run (LCu.remove_params used fnh) m w17 = Returned free_names2 w18
    /\ run
         (UAu.map_uenv uacc4
            (fun uenv => UEu.add_apply_cont_rewrite uenv cont rewrite))
         m w18
       = Returned uacc5 w19
    /\ run (UAu.uenv uacc5) m w19 = Returned uenv w20.

(* The handler stays. If [to_apply_cont] returns, it answers [None]; if the
   next calls return in turn, [can_be_removed_as_invalid] answers [false]
   and [find_unique_continuation_handler] answers [None]. Lines 1072 to
   1097. *)
Definition handler_stays_at (used : BPs) (handler3 : REt)
    (free_names2 : NOt) (uacc5 : UAt) (uenv : UEt) (m : nat)
    (w20 : ocaml_state) : Prop :=
  forall (tmp1 : option ACx.t) (w21 : ocaml_state),
    run (REu.to_apply_cont handler3) m w20 = Returned tmp1 w21 ->
    tmp1 = None
    /\ forall (art2 : Simplify.decl.Are_rebuilding_terms.t)
         (w22 : ocaml_state) (invalid : bool) (w23 : ocaml_state),
         run (UAu.are_rebuilding_terms uacc5) m w21 = Returned art2 w22 ->
         run (REu.can_be_removed_as_invalid handler3 art2) m w22
         = Returned invalid w23 ->
         invalid = false
         /\ forall (art3 : Simplify.decl.Are_rebuilding_terms.t)
              (w24 : ocaml_state)
              (tmp5 : option (Kc * list Simplify.decl.Simple.t))
              (w25 : ocaml_state),
              run (UAu.are_rebuilding_terms uacc5) m w23
              = Returned art3 w24 ->
              run
                (UEu.find_unique_continuation_handler art3 uenv used handler3
                   false free_names2)
                m w24
              = Returned tmp5 w25 ->
              tmp5 = None.

(* Where the handler stays, the calls from the decision to the rebuilding
   of the body return in turn, each run at the fuel [m] from the state
   where the one before ends. They enter the continuation as not inlinable,
   with its handler known, and clear the name occurrences and cost metrics
   of the accumulator. Lines 1072 to 1118, 821 and 822. *)
Definition kept_entry_station (cont : Kc) (used : BPs) (handler3 : REt)
    (is_cold : bool) (free_names2 : NOt) (uacc5 : UAt) (uenv : UEt)
    (m : nat) (w20 w : ocaml_state) (uacc_b2 : UAt) : Prop :=
  exists w21 art2 w22 w23 art3 w24 w25 art4 w26 uenv2 w27 uacc_b w28 uacc_b1
    w29,
    run (REu.to_apply_cont handler3) m w20 = Returned None w21
    /\ run (UAu.are_rebuilding_terms uacc5) m w21 = Returned art2 w22
    /\ run (REu.can_be_removed_as_invalid handler3 art2) m w22
       = Returned false w23
    /\ run (UAu.are_rebuilding_terms uacc5) m w23 = Returned art3 w24
    /\ run
         (UEu.find_unique_continuation_handler art3 uenv used handler3 false
            free_names2)
         m w24
       = Returned None w25
    /\ run (UAu.are_rebuilding_terms uacc5) m w25 = Returned art4 w26
    /\ run
         (UEu.add_non_inlinable_continuation art4 uenv cont is_cold used
            (Simplify.decl.Or_unknown.Known
               (UEu.Handler_tuple handler3 false free_names2)))
         m w26
       = Returned uenv2 w27
    /\ run (UAu.with_uenv uacc5 uenv2) m w27 = Returned uacc_b w28
    /\ run (UAu.clear_name_occurrences uacc_b) m w28 = Returned uacc_b1 w29
    /\ run (UAu.clear_cost_metrics uacc_b1) m w29 = Returned uacc_b2 w.

(* ======================================================================== *)
(* 2. The stations of the body's callback                                   *)
(* ======================================================================== *)

(* This is the test of [rebuild_let_cont_], lines 715 to 731, for "the body
   is one application of the continuation with no argument and no trap
   action", where the text keeps the handler alone. *)
Definition leaves_handler_test (cont : Kc) (re_b : REt) : M bool :=
  let! tmp1 := REu.to_apply_cont re_b in
  match tmp1 with
  | Some apply_cont =>
    let! tmp2 := ACx.continuation apply_cont in
    let! tmp3 := Simplify.decl.Continuation.equal cont tmp2 in
    if negb tmp3
    then ret false
    else
      let! tmp4 := ACx.args apply_cont in
      match tmp4 with
      | [] =>
        let! tmp5 := ACx.trap_action apply_cont in
        Simplify.decl.Option.is_none tmp5
      | _ :: _ => ret false
      end
  | None => ret false
  end.

(* The [Let_cont] is made. If the three calls that fetch the name
   occurrences and cost metrics of [uacc_e0] and count the continuation in
   the body return, the count is not zero; if the next two calls and
   [leaves_handler_test] return, the test answers [false]. *)
Definition let_cont_made_at (cont : Kc) (re_b : REt) (uacc_e0 : UAt)
    (p : nat) (x0 : ocaml_state) : Prop :=
  forall (no_b : NOt) (x1 : ocaml_state) (cm_b : CMt) (x2 : ocaml_state)
    (num : Simplify.decl.Num_occurrences.t) (x3 : ocaml_state),
    run (UAu.name_occurrences uacc_e0) p x0 = Returned no_b x1 ->
    run (UAu.cost_metrics uacc_e0) p x1 = Returned cm_b x2 ->
    run (NOu.count_continuation no_b cont) p x2 = Returned num x3 ->
    num <> Simplify.decl.Num_occurrences.Zero
    /\ forall (traps : bool) (x4 : ocaml_state) (no_b2 : NOt)
         (x5 : ocaml_state) (lh : bool) (x6 : ocaml_state),
         run (NOu.continuation_is_applied_with_traps no_b cont) p x3
         = Returned traps x4 ->
         run (NOu.remove_continuation no_b cont) p x4 = Returned no_b2 x5 ->
         run (leaves_handler_test cont re_b) p x5 = Returned lh x6 ->
         lh = false.

(* On the branch of [let_cont_made_at], the calls of the body's callback on
   [re_b] and [uacc_e0] return in turn, each run at the fuel [p] from the
   state where the one before ends. They count the continuation in the
   body, call [create_non_recursive_let_cont'], join the name occurrences
   [no1] saved at the start, add the saved cost metrics [cm1] and restore
   the upwards environment [ue1]. Lines 649 and 650, 687 to 760, and 666 to
   678. *)
Definition kept_end_station (cont : Kc) (ch : CHt) (free_names2 : NOt)
    (cost : CMt) (no1 : NOt) (cm1 : CMt) (ue1 : UEt) (re_b : REt)
    (uacc_e0 : UAt) (p : nat) (x0 x : ocaml_state) (re_e : REt)
    (uacc_e : UAt) : Prop :=
  exists no_b x1 cm_b x2 num x3 traps x4 no_b2 x5 x6 no_u x7 cm_i x8 cm_k x9
    art x10 x11 no_all x12 uacc1 x13 cm_all x14 uacc2 x15,
    run (UAu.name_occurrences uacc_e0) p x0 = Returned no_b x1
    /\ run (UAu.cost_metrics uacc_e0) p x1 = Returned cm_b x2
    /\ run (NOu.count_continuation no_b cont) p x2 = Returned num x3
    /\ num <> Simplify.decl.Num_occurrences.Zero
    /\ run (NOu.continuation_is_applied_with_traps no_b cont) p x3
       = Returned traps x4
    /\ run (NOu.remove_continuation no_b cont) p x4 = Returned no_b2 x5
    /\ run (leaves_handler_test cont re_b) p x5 = Returned false x6
    /\ run (NOu.union no_b2 free_names2) p x6 = Returned no_u x7
    /\ run (CMu.increase_due_to_let_cont_non_recursive cost) p x7
       = Returned cm_i x8
    /\ run (CMu.op_plus cm_b cm_i) p x8 = Returned cm_k x9
    /\ run (UAu.are_rebuilding_terms uacc_e0) p x9 = Returned art x10
    /\ run (REu.create_non_recursive_let_cont' art cont ch re_b num traps) p
         x10
       = Returned re_e x11
    /\ run (NOu.union no_u no1) p x11 = Returned no_all x12
    /\ run (UAu.with_name_occurrences uacc_e0 no_all) p x12
       = Returned uacc1 x13
    /\ run (CMu.op_plus cm_k cm1) p x13 = Returned cm_all x14
    /\ run (UAu.with_cost_metrics cm_all uacc1) p x14 = Returned uacc2 x15
    /\ run (UAu.with_uenv uacc2 ue1) p x15 = Returned uacc_e x.

(* ======================================================================== *)
(* 3. The statement                                                         *)
(* ======================================================================== *)

(* [mk_simplified_let_cont_handlers] and [mk_simplified_handler_] build the
   handlers of a [Let_cont] of one handler that is not recursive, is not an
   exception handler and is not marked "a single inlinable use". *)
Definition one_kept_handler (at_unit_toplevel : bool) (cont : Kc)
    (params0 : BPs) (sh : SEt) (is_cold0 : bool) (epa0 iepa0 : EPAt)
    (rewrite_ids : RIDs) (original_invariant_params
                          invariant_extra_params : BPs)
    : SEu.simplified_let_cont_handlers :=
  SEu.mk_simplified_let_cont_handlers at_unit_toplevel
    [SEu.Non_recursive cont
       (SEu.mk_simplified_handler_ params0 sh false is_cold0 epa0 iepa0
          rewrite_ids)
       false]
    original_invariant_params invariant_extra_params.

(* The body is rebuilt by [rebuild_expr] on [se_b], whose parts are the
   rest of [se]: the text's local function of [rebuild_expr] on the rest,
   at a fuel, runs as [rebuild_expr] at one more unit of fuel. *)
Definition rebuild_let_cont_kept_calls_statement : Prop :=
  forall (X : expr_readings) (f : fuel) (se : SEt) (uacc : UAt)
    (after_rebuild : ar_type) (n : nat) (s : ocaml_state) (out : REt * UAt)
    (s' : ocaml_state) (rest : SEu.simplified_lets_and_let_conts_)
    (t : SEu.simplified_terminator_)
    (r : Simplify.decl.Removed_operations.t) (c : bool)
    (at_unit_toplevel : bool) (cont : Kc) (params0 : BPs) (sh : SEt)
    (is_cold0 : bool) (epa0 iepa0 : EPAt) (rewrite_ids : RIDs)
    (original_invariant_params invariant_extra_params : BPs) (se_b : SEt),
    simplified_eliminator X ->
    let_cont_eliminators ->
    rebuild_let_cont_text ->
    (* CR-someday mshinwell: This premise leaves out a [Let_cont] of a
       recursive group or of several groups, and an exception handler. *)
    se_parts X se
    = (SEu.Simplified_let_cont
         (one_kept_handler at_unit_toplevel cont params0 sh is_cold0 epa0
            iepa0 rewrite_ids original_invariant_params
            invariant_extra_params)
         rest,
       t, r, c) ->
    se_parts X se_b = (rest, t, r, c) ->
    run (Simplify.Simplify_expr.rebuild_expr f se uacc after_rebuild) n s
    = Returned out s' ->
    exists (g : fuel) (no1 : NOt) (cm1 : CMt) (ue1 : UEt) (params : BPs)
      (epa : EPAt) (v : ocaml_state) (uacc2 : UAt) (cb1 : ar_type),
      f = More (More g)
      /\ handler_station uacc original_invariant_params params0 epa0 iepa0 n
           s no1 cm1 ue1 params epa v uacc2
      /\ run (Simplify.Simplify_expr.rebuild_expr g sh uacc2 cb1) n v
         = Returned out s'
      /\ forall (re_h : REt) (uacc_h : UAt) (m : nat) (w0 : ocaml_state)
           (r1 : REt * UAt) (t1 : ocaml_state),
           run (cb1 re_h uacc_h) m w0 = Returned r1 t1 ->
           exists (rewrite : ACRu.t) (used : BPs) (handler3 : REt)
             (is_cold : bool) (cost : CMt) (ch : CHt) (free_names2 : NOt)
             (uacc5 : UAt) (uenv : UEt) (w20 : ocaml_state),
             entry_prefix_station cont at_unit_toplevel rewrite_ids is_cold0
               params epa re_h uacc_h m w0 rewrite used handler3 is_cold cost
               ch free_names2 uacc5 uenv w20
             (* CR-someday mshinwell: This premise leaves out three kinds
                of rebuilt handler: one that is one application of a
                continuation, for which the text enters a shortcut or, with
                a trap action, the handler as here; one that can be removed
                as invalid; and one for which
                [find_unique_continuation_handler] answers a continuation,
                where the text enters a shortcut. *)
             /\ (handler_stays_at used handler3 free_names2 uacc5 uenv m w20 ->
                 exists (w : ocaml_state) (uacc_b2 : UAt) (cb2 : ar_type),
                   kept_entry_station cont used handler3 is_cold free_names2
                     uacc5 uenv m w20 w uacc_b2
                   /\ run
                        (Simplify.Simplify_expr.rebuild_expr (More g)
                           se_b uacc_b2 cb2)
                        m w
                      = Returned r1 t1
                   /\ forall (re_b : REt) (uacc_e0 : UAt) (p : nat)
                        (x0 : ocaml_state) (r2 : REt * UAt)
                        (t2 : ocaml_state),
                        (* CR-someday mshinwell: This premise leaves
                           out a body in which the count of the
                           continuation is zero, where the text keeps the
                           body alone, and a body that
                           [leaves_handler_test] accepts, where the text
                           keeps the handler alone. *)
                        let_cont_made_at cont re_b uacc_e0 p x0 ->
                        run (cb2 re_b uacc_e0) p x0 = Returned r2 t2 ->
                        exists (x : ocaml_state) (re_e : REt)
                          (uacc_e : UAt),
                          kept_end_station cont ch free_names2 cost no1 cm1
                            ue1 re_b uacc_e0 p x0 x re_e uacc_e
                          /\ run (after_rebuild re_e uacc_e) p x
                             = Returned r2 t2).
