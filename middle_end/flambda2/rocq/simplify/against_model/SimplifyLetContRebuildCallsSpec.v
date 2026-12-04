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

(* The theorem here, proved in SimplifyLetContRebuildCallsProofs.v, is
   about the way up of a [Let_cont] that is not recursive: the calls that
   the Rocq text of Simplify makes from [rebuild_expr] (Simplify_expr.v), on
   a simplified expression whose first part is such a [Let_cont], to the
   call of the [after_rebuild] given. README.md explains the terms way up,
   fuel and Rocq text of Simplify.

   [rebuild_let_cont_calls_statement] takes a [Let_cont] of one handler that
   is not an exception handler and has the mark "a single inlinable use"
   ([one_inlinable_handler]). Where [rebuild_expr] at the fuel [f] returns
   on it, [f] is at least two, and three stages follow. The calls of
   [handler_station] return, and [rebuild_expr] at two units of fuel less,
   on the simplified handler and with some callback [cb1], returns the
   answer and state of the whole call. Wherever [cb1] returns, the calls of
   [body_station] return, and [rebuild_expr] at one unit less than [f], on
   the rest of the expression and with some callback [cb2], returns what
   [cb1] returned. Wherever [cb2] returns and the count of the continuation in
   the body is zero ([count_zero_at]), the calls of [end_station] return,
   and the [after_rebuild] given returns what [cb2] returned.

   The theorem assumes [simplified_eliminator] (SimplifyExprFormsSpec.v) and
   the two claims below, which are not proved: [let_cont_eliminators] and
   [rebuild_let_cont_text]. The lines cited are of Simplify_let_cont_expr.v
   unless another file is named. *)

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

From Stdlib Require Import ZArith List.
From Simplify Require Import Port_monad Kit_laws.
Require Simplify.Simplify_expr Simplify.Simplify_let_cont_expr.
From Simplify.decl Require Apply_cont_rewrite Apply_cont_rewrite_id
  Bound_parameter Bound_parameters Continuation
  Continuation_extra_params_and_args Cost_metrics Name_occurrences
  Num_occurrences Rebuilt_expr Simplified_expr Simplify_common
  Simplify_let_cont_expr Upwards_acc Upwards_env.
From SimplifyAgainstModel Require Import SimplifyExprFormsSpec.
Import ListNotations.

Module LCu := Simplify.Simplify_let_cont_expr.
Module SEu := Simplify.decl.Simplified_expr.
Module UAu := Simplify.decl.Upwards_acc.
Module UEu := Simplify.decl.Upwards_env.
Module NOu := Simplify.decl.Name_occurrences.
Module BPsu := Simplify.decl.Bound_parameters.
Module BPu := Simplify.decl.Bound_parameter.
Module EPAu := Simplify.decl.Continuation_extra_params_and_args.
Module ACRu := Simplify.decl.Apply_cont_rewrite.
Module REu := Simplify.decl.Rebuilt_expr.
Module CMu := Simplify.decl.Cost_metrics.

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
Local Abbreviation ar_type := Simplify.decl.Simplify_common.after_rebuild.

(* ======================================================================== *)
(* 1. The claims                                                            *)
(* ======================================================================== *)

(* The eliminators of the handlers of a [Let_cont] and of one handler run
   their function on the four or seven parts that the maker was given.
   Read: decl/Simplified_expr.v extracts each maker as the record of its
   arguments and each eliminator as the record pattern of its fields. *)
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

(* Where the declared [rebuild_let_cont] returns, its text in
   Simplify_let_cont_expr.v returns the same answer and state at the same
   fuel of the run. The function that rebuilds an expression is
   [rebuild_expr] at a fuel, as in the arm [Simplified_let_cont] of
   Simplify_expr.v. *)
Definition rebuild_let_cont_text : Prop :=
  forall (g : fuel)
    (rebuild_body :
       Simplify.decl.Simplify_common.rebuild
         SEu.simplified_lets_and_let_conts_)
    (pat : SEu.simplified_let_cont_handlers
           * SEu.simplified_lets_and_let_conts_)
    (uacc : UAt) (after_rebuild : ar_type) (n : nat) (s : ocaml_state)
    (a : REt * UAt) (s' : ocaml_state),
    run
      (Simplify.decl.Simplify_let_cont_expr.rebuild_let_cont rebuild_body
         (Simplify.Simplify_expr.rebuild_expr g) pat uacc after_rebuild)
      n s
    = Returned a s' ->
    run
      (LCu.rebuild_let_cont rebuild_body
         (Simplify.Simplify_expr.rebuild_expr g) pat uacc after_rebuild)
      n s
    = Returned a s'.

(* ======================================================================== *)
(* 2. The three stations                                                    *)
(* ======================================================================== *)

(* Before the handler is rebuilt, seven computations return at the fuel [n],
   each from the state where the one before ended (lines 1341 to 1343, 954,
   955 and 966 to 968). They fetch the name occurrences, cost metrics and
   upwards environment of [uacc], clear the first two, and put the handler's
   parameters and extra parameters together with the invariant ones. *)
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

(* From the callback of the handler's rebuilding on [re_h] and [uacc_h],
   twenty-four computations return at the fuel [m], each from the state
   where the one before ended. They enter the rewrite of [cont] in the
   upwards environment, and [cont] as linearly used and inlinable (lines 973
   to 1118, 821 and 822). *)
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

(* The count of the continuation in the body is zero: after the two calls
   that fetch the name occurrences and cost metrics of [uacc_e0], where
   [Name_occurrences.count_continuation] returns, it answers [Zero]. The
   text then keeps the body alone, with no [Let_cont]. *)
Definition count_zero_at (cont : Kc) (uacc_e0 : UAt) (p : nat)
    (x0 : ocaml_state) : Prop :=
  forall (no_b : NOt) (x1 : ocaml_state) (cm_b : CMt) (x2 : ocaml_state)
    (num : Simplify.decl.Num_occurrences.t) (x3 : ocaml_state),
    run (UAu.name_occurrences uacc_e0) p x0 = Returned no_b x1 ->
    run (UAu.cost_metrics uacc_e0) p x1 = Returned cm_b x2 ->
    run (NOu.count_continuation no_b cont) p x2 = Returned num x3 ->
    num = Simplify.decl.Num_occurrences.Zero.

(* From the callback of the body's rebuilding on [uacc_e0], ten computations
   return at the fuel [p], each from the state where the one before ended
   (lines 649 and 650, 687 to 702, and 666 to 678). The count of [cont]
   answers [Zero], [cont] is removed from the body's name occurrences, [no1]
   and [cm1] from [handler_station] are added back, and [ue1] is put back. *)
Definition end_station (cont : Kc) (no1 : NOt) (cm1 : CMt) (ue1 : UEt)
    (uacc_e0 : UAt) (p : nat) (x0 x : ocaml_state) (uacc_e : UAt) : Prop :=
  exists no_b x1 cm_b x2 x3 traps x4 no_b2 x5 no_all x6 uacc1 x7 cm_all x8
    uacc2 x9,
    run (UAu.name_occurrences uacc_e0) p x0 = Returned no_b x1
    /\ run (UAu.cost_metrics uacc_e0) p x1 = Returned cm_b x2
    /\ run (NOu.count_continuation no_b cont) p x2
       = Returned Simplify.decl.Num_occurrences.Zero x3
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

(* This is what the two makers make of the handlers of a [Let_cont] with one
   handler that is not recursive, is not an exception handler and has the
   mark "a single inlinable use". *)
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

(* [rest] is the rest of the lets and let-conts of [se]. The text rebuilds
   it by the local function of [rebuild_expr], which at a fuel runs as
   [rebuild_expr] at one unit more on an expression whose parts are [rest]
   and the parts [t], [r] and [c] of [se]. [se_b] is such an expression. *)
Definition rebuild_let_cont_calls_statement : Prop :=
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
       recursive group or of several groups, an exception handler, and a
       handler without the mark "a single inlinable use". *)
    se_parts X se
    = (SEu.Simplified_let_cont
         (one_inlinable_handler at_unit_toplevel cont params0 sh is_cold0
            epa0 iepa0 rewrite_ids original_invariant_params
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
           exists (w : ocaml_state) (uacc_b2 : UAt) (cb2 : ar_type),
             body_station cont at_unit_toplevel rewrite_ids is_cold0 params
               epa re_h uacc_h m w0 w uacc_b2
             /\ run
                  (Simplify.Simplify_expr.rebuild_expr (More g) se_b
                     uacc_b2 cb2)
                  m w
                = Returned r1 t1
             /\ forall (re_b : REt) (uacc_e0 : UAt) (p : nat)
                  (x0 : ocaml_state) (r2 : REt * UAt) (t2 : ocaml_state),
                  (* CR-someday mshinwell: This premise leaves out a body in
                     which the count of the continuation is not zero; the
                     text then keeps the handler alone or makes a
                     [Let_cont]. *)
                  count_zero_at cont uacc_e0 p x0 ->
                  run (cb2 re_b uacc_e0) p x0 = Returned r2 t2 ->
                  exists (x : ocaml_state) (uacc_e : UAt),
                    end_station cont no1 cm1 ue1 uacc_e0 p x0 x uacc_e
                    /\ run (after_rebuild re_b uacc_e) p x = Returned r2 t2.
