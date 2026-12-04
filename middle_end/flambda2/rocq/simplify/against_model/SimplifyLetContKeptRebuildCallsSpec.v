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

(* THE WAY UP OF A [Let_cont] THAT IS NOT RECURSIVE AND IS KEPT: THE
   CALLS THAT THE TEXT MAKES, from [rebuild_expr] (Simplify_expr.v) on
   a simplified expression whose first part is a [Let_cont] to the
   call of the [after_rebuild] given, on the path where the handler
   stays in the upwards environment as not inlinable and the
   [Let_cont] is made. Proved: SimplifyLetContKeptRebuildCallsProofs.v.
   The file beside SimplifyLetContRebuildCallsSpec.v, which has the
   path of a handler inlined at its one use.

   WHAT IS STATED ([rebuild_let_cont_kept_calls_statement]). Where
   [rebuild_expr] at a fuel returns, on a simplified expression whose
   parts are a [Let_cont] of ONE handler that is not recursive, NOT AN
   EXCEPTION HANDLER and WITHOUT the mark "a single inlinable use"
   ([one_kept_handler]), and the rest:
   1. the fuel has two units and more; the calls of the text to the
      rebuilding of THE HANDLER returned ([handler_station] of
      SimplifyLetContRebuildCallsSpec.v: seven computations); and the
      call of [rebuild_expr], two units of fuel lower, on the
      simplified handler, with a callback of the text, returned the
      same answer at the same state;
   2. WHEREVER THAT CALLBACK RETURNS, on a rebuilt handler and an
      accumulator: the calls of the text to its decision returned
      ([entry_prefix_station]: twenty computations; the rewrite of
      the continuation is made and entered); and, under ONE
      CONDITION THAT SELECTS A BRANCH ([handler_stays_at]: the
      rebuilt handler is not one application of a continuation, is
      not to be removed as invalid, and no handler of the upwards
      environment is the same), the calls of the text to the
      rebuilding of THE BODY returned ([kept_entry_station]: ten
      computations; THE CONTINUATION IS ENTERED AS NOT INLINABLE,
      with the parameters that the rewrite keeps and the handler
      known), and the call of [rebuild_expr], one unit of fuel
      lower, ON AN EXPRESSION WHOSE PARTS ARE THE REST, with a
      callback of the text, returned the same;
   3. WHEREVER THAT CALLBACK RETURNS, on a rebuilt body and an
      accumulator, under ONE CONDITION THAT SELECTS A BRANCH
      ([let_cont_made_at]: the count of the continuation in the body
      does not answer zero, and the test of the text for "the body
      is one application of the continuation with no argument and no
      trap action" answers [false]): the calls of the text to the
      end returned ([kept_end_station]: sixteen computations; THE
      [Let_cont] IS MADE by [create_non_recursive_let_cont'] of the
      continuation handler that part 2 made, the rebuilt body, the
      count and the answer on trap actions), and the call of the
      [after_rebuild] given, on the [Let_cont] made and the
      accumulator made, returned the same.
   One way, of normal returns, each at one execution fuel; nothing of
   a raise or of a run out of fuel; no converse. NO FACT OF THE
   STATES and NO READING OF THE MODEL: the statement has no record of
   states.

   THE TWO CONDITIONS are of the form of [count_zero_at] of
   SimplifyLetContRebuildCallsSpec.v: each says what the computations
   of the text's test answer where they return, at the values and
   the state that the run has there. Nothing here says when they
   hold.

   THE TWO CALLBACKS ARE THOSE OF THE TEXT, AND ARE NOT WRITTEN OUT:
   the statement says that there is a callback with which the call
   returned the same, and what holds wherever that callback returns.
   In the proof each is the closure that the text has there.

   THE BODY IS REBUILT BY [rebuild_expr] IN THE STATEMENT, as in
   SimplifyLetContRebuildCallsSpec.v: the local function of
   [rebuild_expr] on the rest of the lets and let-conts, at a fuel,
   runs as [rebuild_expr] one unit above on an expression with those
   parts ([se_b]).

   THE PREMISES are those of SimplifyLetContRebuildCallsSpec.v: the
   landed group [simplified_eliminator] (SimplifyExprFormsSpec.v);
   the two claims of [let_cont_eliminators], ASSUMED; the claim
   [rebuild_let_cont_text], ASSUMED; and the parts ([se_parts] of
   the expression and of [se_b]).

   LEFT OUT: a [Let_cont] of a recursive group or of several groups;
   a handler with the mark "a single inlinable use"
   (SimplifyLetContRebuildCallsSpec.v has it); an exception handler;
   a rebuilt handler that is one application of a continuation (the
   text then enters a shortcut, or, with a trap action, the handler
   as here); a handler to be removed as invalid; a handler that the
   upwards environment already has (a shortcut); a count of the
   continuation that is zero (the text keeps the body); a body that
   is the one application of the continuation (the text keeps the
   handler alone).

   THE LINES are of Simplify_let_cont_expr.v of the Rocq text. *)

From Stdlib Require Import ZArith List.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.Simplify_expr SimplifyPort.Simplify_let_cont_expr.
From SimplifyPort.decl Require Apply_cont_rewrite Apply_cont_rewrite_id
  Are_rebuilding_terms Bound_parameter Bound_parameters Continuation
  Continuation_extra_params_and_args Cost_metrics Flambda Name_occurrences
  Num_occurrences Option Or_unknown Rebuilt_expr Simplified_expr
  Simplify_common Simplify_let_cont_expr Upwards_acc Upwards_env.
From SimplifyPortAgainstModel Require Import SimplifyExprFormsSpec
  SimplifyLetContRebuildCallsSpec.
Import ListNotations.

Module ACx := SimplifyPort.decl.Flambda.Apply_cont.

Local Abbreviation SEt := SimplifyPort.decl.Simplified_expr.t.
Local Abbreviation UAt := SimplifyPort.decl.Upwards_acc.t.
Local Abbreviation UEt := SimplifyPort.decl.Upwards_env.t.
Local Abbreviation REt := SimplifyPort.decl.Rebuilt_expr.t.
Local Abbreviation NOt := SimplifyPort.decl.Name_occurrences.t.
Local Abbreviation CMt := SimplifyPort.decl.Cost_metrics.t.
Local Abbreviation Kc := SimplifyPort.decl.Continuation.t.
Local Abbreviation BPs := SimplifyPort.decl.Bound_parameters.t.
Local Abbreviation EPAt :=
  SimplifyPort.decl.Continuation_extra_params_and_args.t.
Local Abbreviation RIDs := SimplifyPort.decl.Apply_cont_rewrite_id.Set_.t.
Local Abbreviation CHt := SimplifyPort.decl.Rebuilt_expr.Continuation_handler.t.
Local Abbreviation ar_type := SimplifyPort.decl.Simplify_common.after_rebuild.

(* ======================================================================== *)
(* 1. The stations of the handler's callback                                *)
(* ======================================================================== *)

(* FROM THE CALLBACK OF THE HANDLER'S REBUILDING TO THE DECISION, on
   the rebuilt handler [re_h] and the accumulator [uacc_h]: twenty
   computations, each run at the fuel [m] from the state where the one
   before ended. They are the first twenty of [body_station] of
   SimplifyLetContRebuildCallsSpec.v (the text does the same whatever
   the mark of the handler): the lets around the handler; the rewrite
   of the continuation, made and entered; the parameters that the
   rewrite keeps ([used]); the phantom bindings; the handler as it
   will be entered ([handler3]) and as the [Let_cont] will have it
   ([ch]); its free names without the parameters ([free_names2]) and
   its cost ([cost]); the accumulator with the rewrite entered
   ([uacc5]) and its upwards environment ([uenv]). Lines 973 to
   1049. *)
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

(* A CONDITION THAT SELECTS ONE BRANCH OF THE RUN, at the actual call:
   THE HANDLER STAYS. After the prefix, the text decides what the
   continuation becomes by three computations on the rebuilt handler;
   where they return, the handler is not one application of a
   continuation ([to_apply_cont] answers [None]), it is not to be
   removed as invalid, and no handler of the upwards environment is
   the same ([find_unique_continuation_handler] answers [None]).
   Lines 1072 to 1097. A handler that is one application with a trap
   action also stays in the text; that way is left out here. *)
Definition handler_stays_at (used : BPs) (handler3 : REt)
    (free_names2 : NOt) (uacc5 : UAt) (uenv : UEt) (m : nat)
    (w20 : ocaml_state) : Prop :=
  forall (tmp1 : option ACx.t) (w21 : ocaml_state),
    run (REu.to_apply_cont handler3) m w20 = Returned tmp1 w21 ->
    tmp1 = None
    /\ forall (art2 : SimplifyPort.decl.Are_rebuilding_terms.t)
         (w22 : ocaml_state) (invalid : bool) (w23 : ocaml_state),
         run (UAu.are_rebuilding_terms uacc5) m w21 = Returned art2 w22 ->
         run (REu.can_be_removed_as_invalid handler3 art2) m w22
         = Returned invalid w23 ->
         invalid = false
         /\ forall (art3 : SimplifyPort.decl.Are_rebuilding_terms.t)
              (w24 : ocaml_state)
              (tmp5 : option (Kc * list SimplifyPort.decl.Simple.t))
              (w25 : ocaml_state),
              run (UAu.are_rebuilding_terms uacc5) m w23
              = Returned art3 w24 ->
              run
                (UEu.find_unique_continuation_handler art3 uenv used handler3
                   false free_names2)
                m w24
              = Returned tmp5 w25 ->
              tmp5 = None.

(* FROM THE DECISION TO THE REBUILDING OF THE BODY, where the handler
   stays: ten computations, each run at the fuel [m] from the state
   where the one before ended. The three of the decision, with their
   answers; THE CONTINUATION IS ENTERED AS NOT INLINABLE, with the
   parameters that the rewrite keeps and the handler known; the
   accumulator is cleared of its name occurrences and its cost
   metrics. Lines 1072 to 1118, and 821 and 822. *)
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
            (SimplifyPort.decl.Or_unknown.Known
               (UEu.Handler_tuple handler3 false free_names2)))
         m w26
       = Returned uenv2 w27
    /\ run (UAu.with_uenv uacc5 uenv2) m w27 = Returned uacc_b w28
    /\ run (UAu.clear_name_occurrences uacc_b) m w28 = Returned uacc_b1 w29
    /\ run (UAu.clear_cost_metrics uacc_b1) m w29 = Returned uacc_b2 w.

(* ======================================================================== *)
(* 2. The stations of the body's callback                                   *)
(* ======================================================================== *)

(* THE TEST OF THE TEXT FOR "THE BODY IS ONE APPLICATION OF THE
   CONTINUATION WITH NO ARGUMENT AND NO TRAP ACTION", where the text
   then leaves the handler alone. Written out from the text of
   [rebuild_let_cont_] (lines 715 to 731). *)
Definition leaves_handler_test (cont : Kc) (re_b : REt) : M bool :=
  let! tmp1 := REu.to_apply_cont re_b in
  match tmp1 with
  | Some apply_cont =>
    let! tmp2 := ACx.continuation apply_cont in
    let! tmp3 := SimplifyPort.decl.Continuation.equal cont tmp2 in
    if negb tmp3
    then ret false
    else
      let! tmp4 := ACx.args apply_cont in
      match tmp4 with
      | [] =>
        let! tmp5 := ACx.trap_action apply_cont in
        SimplifyPort.decl.Option.is_none tmp5
      | _ :: _ => ret false
      end
  | None => ret false
  end.

(* A CONDITION THAT SELECTS ONE BRANCH OF THE RUN, at the actual call:
   THE [Let_cont] IS MADE. Where the three computations return that
   read the name occurrences and the cost metrics of the accumulator
   handed to the callback of the body's rebuilding and count the
   continuation in the body, the count is not zero; and where the
   two that follow and the test above return, the test answers
   [false]. *)
Definition let_cont_made_at (cont : Kc) (re_b : REt) (uacc_e0 : UAt)
    (p : nat) (x0 : ocaml_state) : Prop :=
  forall (no_b : NOt) (x1 : ocaml_state) (cm_b : CMt) (x2 : ocaml_state)
    (num : SimplifyPort.decl.Num_occurrences.t) (x3 : ocaml_state),
    run (UAu.name_occurrences uacc_e0) p x0 = Returned no_b x1 ->
    run (UAu.cost_metrics uacc_e0) p x1 = Returned cm_b x2 ->
    run (NOu.count_continuation no_b cont) p x2 = Returned num x3 ->
    num <> SimplifyPort.decl.Num_occurrences.Zero
    /\ forall (traps : bool) (x4 : ocaml_state) (no_b2 : NOt)
         (x5 : ocaml_state) (lh : bool) (x6 : ocaml_state),
         run (NOu.continuation_is_applied_with_traps no_b cont) p x3
         = Returned traps x4 ->
         run (NOu.remove_continuation no_b cont) p x4 = Returned no_b2 x5 ->
         run (leaves_handler_test cont re_b) p x5 = Returned lh x6 ->
         lh = false.

(* TO THE END, from the callback of the body's rebuilding on the
   rebuilt body [re_b] and the accumulator [uacc_e0], where the
   [Let_cont] is made: sixteen computations, each run at the fuel [p]
   from the state where the one before ended. The count of the
   continuation in the body ([num]); the continuation is taken out of
   the name occurrences of the body, which are joined with those of
   the handler; the cost metrics of the two are added; THE [Let_cont]
   IS MADE of the handler [ch] and the rebuilt body ([re_e]); the name
   occurrences, the cost metrics and the upwards environment that the
   accumulator had at the start ([no1], [cm1], [ue1]) are put back.
   Lines 649 and 650, 687 to 760, and 666 to 678. *)
Definition kept_end_station (cont : Kc) (ch : CHt) (free_names2 : NOt)
    (cost : CMt) (no1 : NOt) (cm1 : CMt) (ue1 : UEt) (re_b : REt)
    (uacc_e0 : UAt) (p : nat) (x0 x : ocaml_state) (re_e : REt)
    (uacc_e : UAt) : Prop :=
  exists no_b x1 cm_b x2 num x3 traps x4 no_b2 x5 x6 no_u x7 cm_i x8 cm_k x9
    art x10 x11 no_all x12 uacc1 x13 cm_all x14 uacc2 x15,
    run (UAu.name_occurrences uacc_e0) p x0 = Returned no_b x1
    /\ run (UAu.cost_metrics uacc_e0) p x1 = Returned cm_b x2
    /\ run (NOu.count_continuation no_b cont) p x2 = Returned num x3
    /\ num <> SimplifyPort.decl.Num_occurrences.Zero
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

(* The [Let_cont] of one handler that is not recursive, is no
   exception handler and HAS NOT the mark "a single inlinable use", as
   the two makers make it. *)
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

(* THE CALLS OF THE WAY UP OF A [Let_cont] THAT IS KEPT, IN ONE
   STATEMENT. *)
Definition rebuild_let_cont_kept_calls_statement : Prop :=
  forall (X : expr_readings) (f : fuel) (se : SEt) (uacc : UAt)
    (after_rebuild : ar_type) (n : nat) (s : ocaml_state) (out : REt * UAt)
    (s' : ocaml_state) (rest : SEu.simplified_lets_and_let_conts_)
    (t : SEu.simplified_terminator_)
    (r : SimplifyPort.decl.Removed_operations.t) (c : bool)
    (at_unit_toplevel : bool) (cont : Kc) (params0 : BPs) (sh : SEt)
    (is_cold0 : bool) (epa0 iepa0 : EPAt) (rewrite_ids : RIDs)
    (original_invariant_params invariant_extra_params : BPs) (se_b : SEt),
    simplified_eliminator X ->
    let_cont_eliminators ->
    rebuild_let_cont_text ->
    se_parts X se
    = (SEu.Simplified_let_cont
         (one_kept_handler at_unit_toplevel cont params0 sh is_cold0 epa0
            iepa0 rewrite_ids original_invariant_params
            invariant_extra_params)
         rest,
       t, r, c) ->
    se_parts X se_b = (rest, t, r, c) ->
    run (SimplifyPort.Simplify_expr.rebuild_expr f se uacc after_rebuild) n s
    = Returned out s' ->
    exists (g : fuel) (no1 : NOt) (cm1 : CMt) (ue1 : UEt) (params : BPs)
      (epa : EPAt) (v : ocaml_state) (uacc2 : UAt) (cb1 : ar_type),
      f = More (More g)
      /\ handler_station uacc original_invariant_params params0 epa0 iepa0 n
           s no1 cm1 ue1 params epa v uacc2
      /\ run (SimplifyPort.Simplify_expr.rebuild_expr g sh uacc2 cb1) n v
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
             /\ (handler_stays_at used handler3 free_names2 uacc5 uenv m w20 ->
                 exists (w : ocaml_state) (uacc_b2 : UAt) (cb2 : ar_type),
                   kept_entry_station cont used handler3 is_cold free_names2
                     uacc5 uenv m w20 w uacc_b2
                   /\ run
                        (SimplifyPort.Simplify_expr.rebuild_expr (More g)
                           se_b uacc_b2 cb2)
                        m w
                      = Returned r1 t1
                   /\ forall (re_b : REt) (uacc_e0 : UAt) (p : nat)
                        (x0 : ocaml_state) (r2 : REt * UAt)
                        (t2 : ocaml_state),
                        let_cont_made_at cont re_b uacc_e0 p x0 ->
                        run (cb2 re_b uacc_e0) p x0 = Returned r2 t2 ->
                        exists (x : ocaml_state) (re_e : REt)
                          (uacc_e : UAt),
                          kept_end_station cont ch free_names2 cost no1 cm1
                            ue1 re_b uacc_e0 p x0 x re_e uacc_e
                          /\ run (after_rebuild re_e uacc_e) p x
                             = Returned r2 t2).
