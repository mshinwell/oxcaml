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

(* CR mshinwell: the three definitions [handler_station],
   [body_station] and [end_station] say calls of the bodies of
   [prepare_to_rebuild_handlers], [rebuild_single_non_recursive_handler],
   [prepare_to_rebuild_body] and [rebuild_let_cont_] of
   Simplify_let_cont_expr.v (which begin at its lines 1310, 946, 810
   and 642) in the order of that text, each applied to the values
   that the calls before it answered; three sub-expressions of that
   text are written out inside them (the function given to
   [Bound_parameters.filter], the mark of a cold handler, the
   function given to [UA.map_uenv]). That file follows
   middle_end/flambda2/simplify/simplify_let_cont_expr.ml (Git blob
   1e6776fc47b1065bac6f7441cda8d138509731a2), a file under the
   compiler's licence (LGPL-2.1 with the special exception on linking,
   the file LICENSE at the root of this repository). The head above
   is the MIT head of this folder. Which notice should this file
   carry: the donor's head, this one, or both with separately scoped
   notices? *)

(* THE WAY UP OF A [Let_cont] THAT IS NOT RECURSIVE: THE CALLS THAT THE
   TEXT MAKES, from [rebuild_expr] (Simplify_expr.v) on a simplified
   expression whose first part is a [Let_cont] to the call of the
   [after_rebuild] given. Proved: SimplifyLetContRebuildCallsProofs.v.

   WHAT IS STATED ([rebuild_let_cont_calls_statement]). Where
   [rebuild_expr] at a fuel returns, on a simplified expression whose
   parts are a [Let_cont] of ONE handler that is not recursive, NOT AN
   EXCEPTION HANDLER and marked "a single inlinable use", and the
   rest:
   1. the fuel has two units and more; the calls of the text to the
      rebuilding of THE HANDLER returned ([handler_station]: seven
      computations); and the call of [rebuild_expr], two units of
      fuel lower, on the simplified handler, with a callback of the
      text, returned the same answer at the same state;
   2. WHEREVER THAT CALLBACK RETURNS, on a rebuilt handler and an
      accumulator: the calls of the text to the rebuilding of THE
      BODY returned ([body_station]: twenty-four computations; the
      continuation is entered in the upwards environment as linearly
      used and inlinable); and the call of [rebuild_expr], one unit
      of fuel lower, ON AN EXPRESSION WHOSE PARTS ARE THE REST, with
      a callback of the text, returned the same;
   3. WHEREVER THAT CALLBACK RETURNS, on a rebuilt body and an
      accumulator, under ONE CONDITION THAT SELECTS A BRANCH
      ([count_zero_at]: the count of the continuation in the body
      answers zero, so that the text keeps the body and no
      [Let_cont]): the calls of the text to the end returned
      ([end_station]: ten computations), and the call of the
      [after_rebuild] given, on the rebuilt body and the accumulator
      made, returned the same.
   One way, of normal returns, each at one execution fuel; nothing of
   a raise or of a run out of fuel; no converse. NO FACT OF THE
   STATES and NO READING OF THE MODEL: the statement has no record of
   states.

   THE TWO CALLBACKS ARE THOSE OF THE TEXT, AND ARE NOT WRITTEN OUT:
   the statement says that there is a callback with which the call
   returned the same, and what holds wherever that callback returns.
   In the proof each is the closure that the text has there.

   THE BODY IS REBUILT BY [rebuild_expr] IN THE STATEMENT. The text
   rebuilds it by the local function of [rebuild_expr] on the rest of
   the lets and let-conts; that function at a fuel runs as
   [rebuild_expr] one unit above on an expression with those parts
   (the landed [simplified_eliminator]), and the statement takes such
   an expression ([se_b]).

   THE PREMISES.
   - The landed group [simplified_eliminator] (SimplifyExprFormsSpec.v).
   - TWO CLAIMS, ASSUMED ([let_cont_eliminators]): the eliminator of
     the handlers of a [Let_cont], on what its maker made of four
     parts, runs its function on those parts; the same of the
     eliminator and the maker of one handler, of seven parts.
   - A CLAIM, ASSUMED ([rebuild_let_cont_text]): the declared
     [rebuild_let_cont] returns as its text, at [rebuild_expr] of a
     fuel for the rebuilding of expressions.
   - The parts: the expression reads as the [Let_cont] made by the two
     makers and the rest ([se_parts]); [se_b] reads as the rest with
     the same terminator.
   LEFT OUT: a [Let_cont] of a recursive group or of several groups;
   a handler without the mark "a single inlinable use" (the text then
   looks at the rebuilt handler: a shortcut, an invalid handler, a
   handler that stays); an exception handler; a count of the
   continuation that is not zero (the text then keeps the handler
   alone or makes a [Let_cont]).

   THE LINES are of Simplify_let_cont_expr.v and of Simplify_expr.v
   of the Rocq text. *)

From Stdlib Require Import ZArith List.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.Simplify_expr SimplifyPort.Simplify_let_cont_expr.
From SimplifyPort.decl Require Apply_cont_rewrite Apply_cont_rewrite_id
  Bound_parameter Bound_parameters Continuation
  Continuation_extra_params_and_args Cost_metrics Name_occurrences
  Num_occurrences Rebuilt_expr Simplified_expr Simplify_common
  Simplify_let_cont_expr Upwards_acc Upwards_env.
From SimplifyPortAgainstModel Require Import SimplifyExprFormsSpec.
Import ListNotations.

Module LCu := SimplifyPort.Simplify_let_cont_expr.
Module SEu := SimplifyPort.decl.Simplified_expr.
Module UAu := SimplifyPort.decl.Upwards_acc.
Module UEu := SimplifyPort.decl.Upwards_env.
Module NOu := SimplifyPort.decl.Name_occurrences.
Module BPsu := SimplifyPort.decl.Bound_parameters.
Module BPu := SimplifyPort.decl.Bound_parameter.
Module EPAu := SimplifyPort.decl.Continuation_extra_params_and_args.
Module ACRu := SimplifyPort.decl.Apply_cont_rewrite.
Module REu := SimplifyPort.decl.Rebuilt_expr.
Module CMu := SimplifyPort.decl.Cost_metrics.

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
Local Abbreviation ar_type := SimplifyPort.decl.Simplify_common.after_rebuild.

(* ======================================================================== *)
(* 1. The claims                                                            *)
(* ======================================================================== *)

(* TWO CLAIMS, ASSUMED. The eliminator of the handlers of a [Let_cont],
   on what the maker made of four parts, runs its function on those
   parts; the eliminator of one handler, on what its maker made of
   seven parts, runs its function on those parts. Read: decl/
   Simplified_expr.v, where each maker is extracted as the record of
   its arguments and each eliminator as the record pattern of the
   fields. *)
Definition let_cont_eliminators : Prop :=
  (forall (Res : Type) (at_unit_toplevel : bool)
     (groups : list SEu.simplified_handlers_group)
     (original_invariant_params invariant_extra_params : BPs)
     (f : bool -> list SEu.simplified_handlers_group -> BPs -> BPs -> M Res)
     (n : nat) (s : ocaml_state),
     run
       (SEu.match_simplified_let_cont_handlers
          (SEu.mk_simplified_let_cont_handlers at_unit_toplevel groups
             original_invariant_params invariant_extra_params)
          f)
       n s
     = run
         (f at_unit_toplevel groups original_invariant_params
            invariant_extra_params)
         n s)
  /\ forall (Res : Type) (params : BPs) (simplified_handler : SEt)
       (is_exn_handler is_cold : bool)
       (extra_params_and_args invariant_extra_params_and_args : EPAt)
       (rewrite_ids : RIDs)
       (f : BPs -> SEt -> bool -> bool -> EPAt -> EPAt -> RIDs -> M Res)
       (n : nat) (s : ocaml_state),
       run
         (SEu.match_simplified_handler_
            (SEu.mk_simplified_handler_ params simplified_handler
               is_exn_handler is_cold extra_params_and_args
               invariant_extra_params_and_args rewrite_ids)
            f)
         n s
       = run
           (f params simplified_handler is_exn_handler is_cold
              extra_params_and_args invariant_extra_params_and_args
              rewrite_ids)
           n s.

(* A CLAIM, ASSUMED. The declared [rebuild_let_cont] returns as its
   text, where the function that rebuilds an expression is
   [rebuild_expr] at a fuel (Simplify_expr.v, the arm
   [Simplified_let_cont] of the local function): one way, of a
   return, at the same fuel, with the same answer and the same state
   after. *)
Definition rebuild_let_cont_text : Prop :=
  forall (g : fuel)
    (rebuild_body :
       SimplifyPort.decl.Simplify_common.rebuild
         SEu.simplified_lets_and_let_conts_)
    (pat : SEu.simplified_let_cont_handlers
           * SEu.simplified_lets_and_let_conts_)
    (uacc : UAt) (after_rebuild : ar_type) (n : nat) (s : ocaml_state)
    (a : REt * UAt) (s' : ocaml_state),
    run
      (SimplifyPort.decl.Simplify_let_cont_expr.rebuild_let_cont rebuild_body
         (SimplifyPort.Simplify_expr.rebuild_expr g) pat uacc after_rebuild)
      n s
    = Returned a s' ->
    run
      (LCu.rebuild_let_cont rebuild_body
         (SimplifyPort.Simplify_expr.rebuild_expr g) pat uacc after_rebuild)
      n s
    = Returned a s'.

(* ======================================================================== *)
(* 2. The three stations                                                    *)
(* ======================================================================== *)

(* TO THE REBUILDING OF THE HANDLER: seven computations, each run at
   the fuel [n] from the state where the one before ended. The first
   three read what the accumulator given has (its name occurrences,
   its cost metrics, its upwards environment), which the end puts
   back; then the accumulator is cleared of the first two; the
   parameters and the extra parameters of the handler are put
   together. Lines 1341 to 1343, 954 and 955, 966 to 968. *)
Definition handler_station (uacc : UAt)
    (original_invariant_params params0 : BPs) (epa0 iepa0 : EPAt) (n : nat)
    (s : ocaml_state) (no1 : NOt) (cm1 : CMt) (ue1 : UEt) (params : BPs)
    (epa : EPAt) (v : ocaml_state) (uacc2 : UAt) : Prop :=
  exists v1 v2 v3 uacc1 v4 v5 v6,
    run (UAu.name_occurrences uacc) n s = Returned no1 v1
    /\ run (UAu.cost_metrics uacc) n v1 = Returned cm1 v2
    /\ run (UAu.uenv uacc) n v2 = Returned ue1 v3
    /\ run (UAu.clear_cost_metrics uacc) n v3 = Returned uacc1 v4
    /\ run (UAu.clear_name_occurrences uacc1) n v4 = Returned uacc2 v5
    /\ run (BPsu.append original_invariant_params params0) n v5
       = Returned params v6
    /\ run (EPAu.concat epa0 iepa0) n v6 = Returned epa v.

(* TO THE REBUILDING OF THE BODY, from the callback of the handler's
   rebuilding on the rebuilt handler [re_h] and the accumulator
   [uacc_h]: twenty-four computations, each run at the fuel [m] from
   the state where the one before ended. The rewrite of the
   continuation is made and entered; THE CONTINUATION IS ENTERED AS
   LINEARLY USED AND INLINABLE, with the parameters that the rewrite
   keeps and the rebuilt handler; the accumulator is cleared of its
   name occurrences and its cost metrics. Lines 973 to 1118, and 821
   and 822. *)
Definition body_station (cont : Kc) (at_unit_toplevel : bool)
    (rewrite_ids : RIDs) (is_cold0 : bool) (params : BPs) (epa : EPAt)
    (re_h : REt) (uacc_h : UAt) (m : nat) (w0 w : ocaml_state)
    (uacc_b2 : UAt) : Prop :=
  exists handler1 uacc3 free_names cost w1 epa1 w2 epa2 w3 epa3 w4 removed w5
    required w6 rewrite w7 inv used w8 w9 unused w10 phantom w11 handler2
    uacc4 w12 fnh w13 handler3 w14 is_cold w15 art w16 ch w17 free_names2 w18
    uacc5 w19 uenv w20 uenv2 w21 uacc_b w22 uacc_b1 w23,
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
    /\ run (UAu.uenv uacc5) m w19 = Returned uenv w20
    /\ run
         (UEu.add_linearly_used_inlinable_continuation uenv cont used
            handler3 fnh cost)
         m w20
       = Returned uenv2 w21
    /\ run (UAu.with_uenv uacc5 uenv2) m w21 = Returned uacc_b w22
    /\ run (UAu.clear_name_occurrences uacc_b) m w22 = Returned uacc_b1 w23
    /\ run (UAu.clear_cost_metrics uacc_b1) m w23 = Returned uacc_b2 w.

(* A CONDITION THAT SELECTS ONE BRANCH OF THE RUN, at the actual call:
   after the two computations that read the accumulator handed to the
   callback of the body's rebuilding, where
   [Name_occurrences.count_continuation] returns, it answers zero. *)
Definition count_zero_at (cont : Kc) (uacc_e0 : UAt) (p : nat)
    (x0 : ocaml_state) : Prop :=
  forall (no_b : NOt) (x1 : ocaml_state) (cm_b : CMt) (x2 : ocaml_state)
    (num : SimplifyPort.decl.Num_occurrences.t) (x3 : ocaml_state),
    run (UAu.name_occurrences uacc_e0) p x0 = Returned no_b x1 ->
    run (UAu.cost_metrics uacc_e0) p x1 = Returned cm_b x2 ->
    run (NOu.count_continuation no_b cont) p x2 = Returned num x3 ->
    num = SimplifyPort.decl.Num_occurrences.Zero.

(* TO THE END, from the callback of the body's rebuilding on the
   accumulator [uacc_e0]: ten computations, each run at the fuel [p]
   from the state where the one before ended. The count of the
   continuation in the body answers zero; the continuation is taken
   out of the name occurrences; the name occurrences, the cost
   metrics and the upwards environment that the accumulator had at
   the start ([no1], [cm1], [ue1]) are put back. Lines 649 and 650,
   687 to 702, and 666 to 678. *)
Definition end_station (cont : Kc) (no1 : NOt) (cm1 : CMt) (ue1 : UEt)
    (uacc_e0 : UAt) (p : nat) (x0 x : ocaml_state) (uacc_e : UAt) : Prop :=
  exists no_b x1 cm_b x2 x3 traps x4 no_b2 x5 no_all x6 uacc1 x7 cm_all x8
    uacc2 x9,
    run (UAu.name_occurrences uacc_e0) p x0 = Returned no_b x1
    /\ run (UAu.cost_metrics uacc_e0) p x1 = Returned cm_b x2
    /\ run (NOu.count_continuation no_b cont) p x2
       = Returned SimplifyPort.decl.Num_occurrences.Zero x3
    /\ run (NOu.continuation_is_applied_with_traps no_b cont) p x3
       = Returned traps x4
    /\ run (NOu.remove_continuation no_b cont) p x4 = Returned no_b2 x5
    /\ run (NOu.union no_b2 no1) p x5 = Returned no_all x6
    /\ run (UAu.with_name_occurrences uacc_e0 no_all) p x6
       = Returned uacc1 x7
    /\ run (CMu.op_plus cm_b cm1) p x7 = Returned cm_all x8
    /\ run (UAu.with_cost_metrics cm_all uacc1) p x8 = Returned uacc2 x9
    /\ run (UAu.with_uenv uacc2 ue1) p x9 = Returned uacc_e x.

(* ======================================================================== *)
(* 3. The statement                                                         *)
(* ======================================================================== *)

(* The [Let_cont] of one handler that is not recursive, is no
   exception handler and has the mark "a single inlinable use", as
   the two makers make it. *)
Definition one_inlinable_handler (at_unit_toplevel : bool) (cont : Kc)
    (params0 : BPs) (sh : SEt) (is_cold0 : bool) (epa0 iepa0 : EPAt)
    (rewrite_ids : RIDs) (original_invariant_params
                          invariant_extra_params : BPs)
    : SEu.simplified_let_cont_handlers :=
  SEu.mk_simplified_let_cont_handlers at_unit_toplevel
    [SEu.Non_recursive cont
       (SEu.mk_simplified_handler_ params0 sh false is_cold0 epa0 iepa0
          rewrite_ids)
       true]
    original_invariant_params invariant_extra_params.

(* THE CALLS OF THE WAY UP, IN ONE STATEMENT. *)
Definition rebuild_let_cont_calls_statement : Prop :=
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
         (one_inlinable_handler at_unit_toplevel cont params0 sh is_cold0
            epa0 iepa0 rewrite_ids original_invariant_params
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
           exists (w : ocaml_state) (uacc_b2 : UAt) (cb2 : ar_type),
             body_station cont at_unit_toplevel rewrite_ids is_cold0 params
               epa re_h uacc_h m w0 w uacc_b2
             /\ run
                  (SimplifyPort.Simplify_expr.rebuild_expr (More g) se_b
                     uacc_b2 cb2)
                  m w
                = Returned r1 t1
             /\ forall (re_b : REt) (uacc_e0 : UAt) (p : nat)
                  (x0 : ocaml_state) (r2 : REt * UAt) (t2 : ocaml_state),
                  count_zero_at cont uacc_e0 p x0 ->
                  run (cb2 re_b uacc_e0) p x0 = Returned r2 t2 ->
                  exists (x : ocaml_state) (uacc_e : UAt),
                    end_station cont no1 cm1 ue1 uacc_e0 p x0 x uacc_e
                    /\ run (after_rebuild re_b uacc_e) p x = Returned r2 t2.
