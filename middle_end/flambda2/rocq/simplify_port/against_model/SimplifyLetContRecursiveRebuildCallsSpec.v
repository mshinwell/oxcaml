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

(* CR mshinwell: the six definitions [rec_up_prefix_station],
   [rec_up_pick_station], [rec_up_enter_station], [rec_up_exit_station],
   [rec_up_body_station] and [rec_up_end_station], and the two
   [rec_up_next_station] and [rec_up_last_station], say calls of the
   bodies of [prepare_to_rebuild_handlers],
   [rebuild_continuation_handlers_loop] (its arm of a recursive group
   and the local loop of that arm), [rebuild_single_recursive_handler],
   [prepare_to_rebuild_body] and [rebuild_let_cont_] (its arm of a
   recursive group) of Simplify_let_cont_expr.v, which begin at its
   lines 1310, 1196, 1129, 810 and 642, in the order of that text,
   each applied to the values that the calls before it answered; six
   sub-expressions of that text are written out inside them (the
   function given to [Continuation.Map.fold], the function given to
   [Bound_parameters.filter], the function given to
   [Continuation.Lmap.map] and the three functions given to
   [Continuation.Lmap.fold]), and one definition makes the record
   that the text makes of a handler rebuilt ([rec_up_rebuilt]). That
   file follows middle_end/flambda2/simplify/simplify_let_cont_expr.ml
   (Git blob 1e6776fc47b1065bac6f7441cda8d138509731a2), a file under
   the compiler's licence (LGPL-2.1 with the special exception on
   linking, the file LICENSE at the root of this repository). The
   head above is the MIT head of this folder. Which notice should
   this file carry: the donor's head, this one, or both with
   separately scoped notices? *)

(* THE WAY UP OF A RECURSIVE [Let_cont]: THE CALLS THAT THE TEXT MAKES,
   from [rebuild_expr] (Simplify_expr.v) on a simplified expression
   whose first part is a [Let_cont] of ONE RECURSIVE GROUP to the call
   of the [after_rebuild] given. Proved:
   SimplifyLetContRecursiveRebuildCallsProofs.v.

   NO FACT OF THE STATES AND NO READING OF THE MODEL: the statement
   has no record of states. It says, of computations of the text,
   that each RETURNED, at one execution fuel, from the state where
   the one before ended. One way, of normal returns; nothing of a
   raise or of a run out of fuel; no converse.

   THE PATH, in the order of the text.
   1. TO THE LOOP ([rec_up_prefix_station], four computations): what
      the accumulator given has is read (its name occurrences, its
      cost metrics, its upwards environment), which the end puts
      back; then THE REWRITES OF THE CONTINUATIONS OF THE GROUP ARE
      MADE AND ENTERED, by [Continuation.Map.fold] over the handlers
      (ONE computation here: the fold is a declared function, and
      what it does with the function of the text is not stepped
      through). Then the local loop of the text is called on the
      handlers, with no invariant parameters yet and no handler
      rebuilt.
   2. ONE TURN OF THE LOOP, wherever the loop is called. The loop
      takes the least binding of the handlers that remain.
      - WHERE THERE IS ONE ([rec_up_pick_station], two computations;
        [rec_up_enter_station], two): the accumulator is cleared of
        its cost metrics and its name occurrences, and
        [rebuild_expr], two units of fuel below the outer call, is
        called on the simplified handler, with a callback of the
        text; wherever that callback returns ([rec_up_exit_station],
        twelve computations; [rec_up_next_station], one or two): the
        rewrite of the continuation is found in the upwards
        environment; the handler is made with the parameters that
        the rewrite keeps as variant; the invariant parameters that
        the rewrite keeps are those of the turns before, where there
        was one; the handler rebuilt is added, and THE LOOP IS CALLED
        AGAIN, one unit of its fuel lower.
      - WHERE THERE IS NONE ([rec_up_last_station], two
        computations): the continuation of the loop is called on the
        invariant parameters and the handlers rebuilt.
   3. WHEREVER THE CONTINUATION OF THE LOOP RETURNS
      ([rec_up_body_station], two computations): the accumulator is
      cleared, and [rebuild_expr], one unit of fuel below the outer
      call, is called ON AN EXPRESSION WHOSE PARTS ARE THE REST, with
      a callback of the text.
   4. WHEREVER THAT CALLBACK RETURNS ([rec_up_end_station], fifteen
      computations): the recursive [Let_cont] is made of the handlers
      rebuilt around the rebuilt body; the name occurrences, the cost
      metrics and the upwards environment that the accumulator had
      at the start are put back; and the [after_rebuild] given is
      called.

   THE CALLBACKS, THE LOOP AND ITS CONTINUATION ARE THOSE OF THE TEXT,
   AND ARE NOT WRITTEN OUT: the statement says that there are a loop
   function and a continuation with which the calls returned the
   same, and what holds wherever each returns. In the proof each is
   the closure that the text has there. The statement says of a call
   of the loop at ANY continuation what the text does; the text
   calls the loop with the one continuation.

   THE BODY IS REBUILT BY [rebuild_expr] IN THE STATEMENT, as in
   SimplifyLetContRebuildCallsSpec.v: the text rebuilds it by the
   local function of [rebuild_expr] on the rest, which runs as
   [rebuild_expr] one unit above on an expression with those parts
   ([se_b]).

   THE PREMISES.
   - The landed group [simplified_eliminator] (SimplifyExprFormsSpec.v).
   - TWO CLAIMS, ASSUMED ([let_cont_eliminators]) and A CLAIM, ASSUMED
     ([rebuild_let_cont_text]), of SimplifyLetContRebuildCallsSpec.v.
   - A CLAIM, ASSUMED ([simplified_handler_made]): every simplified
     handler is what the maker makes of seven parts. The handlers
     come out of a map of the compiler, which the text reads by a
     declared function; the eliminator is stepped through at what
     the maker made only.
   - The parts: the expression reads as the [Let_cont] of one
     recursive group and the rest ([se_parts]); [se_b] reads as the
     rest with the same terminator.
   LEFT OUT: a [Let_cont] of several groups, or of one group that is
   not recursive (SimplifyLetContRebuildCallsSpec.v has one branch of
   that); the text of [make_rewrite_for_recursive_continuation],
   which the fold is given; a turn where the rewrite is not found or
   the invariant parameters differ (the text raises a fatal error:
   such a run does not return).

   THE FUEL. The loop holds the fuel of the run of the outer call,
   read by the text; each turn takes one unit of it. The statement
   says of the loop's fuel only that each turn takes one unit
   ([fl = More g']) and that the next call is at the rest.

   THE NAMES IN THE STATIONS: a value that only the station reads is
   [v1], [v2], ...; a state inside it is [s1], [s2], .... Six of the
   stations were made from the hypotheses of the proof by a script;
   the proof checks each against the text.

   THE LINES are of Simplify_let_cont_expr.v of the Rocq text. *)

From Stdlib Require Import ZArith List Bool.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.Simplify_expr SimplifyPort.Simplify_let_cont_expr.
From SimplifyPort.decl Require Apply_cont_rewrite Apply_cont_rewrite_id
  Are_rebuilding_terms Bound_parameter Bound_parameters Continuation
  Continuation_extra_params_and_args Cost_metrics Name_occurrences
  Num_occurrences Rebuilt_expr Simplified_expr Simplify_common
  Simplify_let_cont_expr Upwards_acc Upwards_env.
From SimplifyPortAgainstModel Require Import SimplifyExprFormsSpec
  SimplifyLetContRebuildCallsSpec.
Import ListNotations.

Module KMu := SimplifyPort.decl.Continuation.Map.
Module KLu := SimplifyPort.decl.Continuation.Lmap.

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
(* 1. The claim, the types of the loop, and a record that the text makes    *)
(* ======================================================================== *)

(* A CLAIM, ASSUMED. Every simplified handler is what the maker makes
   of seven parts. Read: decl/Simplified_expr.v, where the type is
   the compiler's record and the maker is extracted as the record of
   its arguments. *)
Definition simplified_handler_made : Prop :=
  forall h : SEu.simplified_handler_,
    exists (params : BPs) (sh : SEt) (ie ic : bool) (epa iepa : EPAt)
      (rids : RIDs),
      h = SEu.mk_simplified_handler_ params sh ie ic epa iepa rids.

(* The type of the continuation of the loop: the invariant parameters,
   the handlers rebuilt, the accumulator. *)
Definition up_k_type : Type :=
  BPs -> KLu.t LCu.rebuilt_handler -> UAt -> M (REt * UAt).

(* The type of the local loop of the arm of a recursive group: its
   fuel, the accumulator, the invariant parameters so far, the
   handlers that remain, the handlers rebuilt, its continuation. *)
Definition up_loop_type : Type :=
  fuel -> UAt -> option BPs -> KMu.t SEu.simplified_handler_ ->
  KLu.t LCu.rebuilt_handler -> up_k_type -> M (REt * UAt).

(* The record that the text makes of a handler rebuilt (lines 1187 to
   1190). *)
Definition rec_up_rebuilt (ch : REu.Continuation_handler.t) (re_h1 : REt)
    (no_h : NOt) (cm_h : CMt) : LCu.rebuilt_handler :=
  {| LCu.handler := ch;
     LCu.handler_expr := re_h1;
     LCu.name_occurrences_of_handler := no_h;
     LCu.cost_metrics_of_handler := cm_h |}.

(* The [Let_cont] of one recursive group, as the maker makes it. *)
Definition one_recursive_group (at_unit_toplevel : bool)
    (hsmap : KMu.t SEu.simplified_handler_)
    (original_invariant_params invariant_extra_params : BPs)
    : SEu.simplified_let_cont_handlers :=
  SEu.mk_simplified_let_cont_handlers at_unit_toplevel [SEu.Recursive hsmap]
    original_invariant_params invariant_extra_params.

(* ======================================================================== *)
(* 2. The stations                                                          *)
(* ======================================================================== *)

(* TO THE LOOP: four computations at the fuel [n] from the state [s],
   each from the state where the one before ended. The first three
   read what the accumulator given has ([no1], [cm1], [ue1]); the
   fourth is the fold that makes and enters the rewrites of the
   continuations of the group ([uacc_r]). Lines 1341 to 1343, and
   1237 to 1248. *)
Definition rec_up_prefix_station (uacc : UAt) (oip : BPs) (hsmap : KMu.t
    SEu.simplified_handler_) (n : nat) (s : ocaml_state) (no1 : NOt) (cm1 :
    CMt) (ue1 : UEt) (uacc_r : UAt) (v : ocaml_state) : Prop :=
  exists s1 s2 s3,
    run (Simplify_import.UA.name_occurrences uacc) n s = Returned no1 s1
    /\ run (Simplify_import.UA.cost_metrics uacc) n s1 = Returned cm1 s2
    /\ run (Simplify_import.UA.uenv uacc) n s2 = Returned ue1 s3
    /\ run (Continuation.Map.fold (fun (cont : Continuation.Map.key) (handler
       : decl.Simplified_expr.simplified_handler_) (uacc : UAt) =>
       decl.Simplified_expr.match_simplified_handler_ handler (fun (params :
       BPs) (_ : SEt) (_ is_cold : bool) (extra_params_and_args
       invariant_extra_params_and_args : EPAt) (rewrite_ids : RIDs) =>
       LCu.make_rewrite_for_recursive_continuation uacc cont is_cold oip
       invariant_extra_params_and_args params extra_params_and_args
       rewrite_ids)) hsmap uacc) n s3 = Returned uacc_r v.

(* THE LOOP TAKES A HANDLER: two computations at the fuel [p] from the
   state [x0]. The least binding of the handlers that remain is a
   continuation [cont] and a handler of seven parts; it is taken out
   ([remaining1]). Lines 1263 and 1270. *)
Definition rec_up_pick_station (remaining : Continuation.Map.t
    decl.Simplified_expr.simplified_handler_) (p : nat) (x0 : ocaml_state)
    (cont : Continuation.Map.key) (params : BPs) (sh : SEt) (ie : bool) (ic :
    bool) (epa : EPAt) (iepa : EPAt) (rids : RIDs) (remaining1 :
    Continuation.Map.t decl.Simplified_expr.simplified_handler_) (x1 :
    ocaml_state) : Prop :=
  exists s1,
    run (Continuation.Map.min_binding_opt remaining) p x0 = Returned (Some
       (cont, SEu.mk_simplified_handler_ params sh ie ic epa iepa rids)) s1
    /\ run (Continuation.Map.remove cont remaining) p s1 = Returned remaining1
       x1.

(* TO THE REBUILDING OF THE HANDLER: two computations from the state
   [x1]: the accumulator is cleared of its cost metrics and of its
   name occurrences ([uacc2]). Lines 1137 and 1138. *)
Definition rec_up_enter_station (uacc_l : UAt) (p : nat) (x1 : ocaml_state)
    (uacc2 : UAt) (x2 : ocaml_state) : Prop :=
  exists v1 s1,
    run (Simplify_import.UA.clear_cost_metrics uacc_l) p x1 = Returned v1 s1
    /\ run (Simplify_import.UA.clear_name_occurrences v1) p s1 = Returned
       uacc2 x2.

(* FROM THE CALLBACK OF THE HANDLER'S REBUILDING, on the rebuilt
   handler [re_h] and the accumulator [uacc_h]: twelve computations at
   the fuel [q] from the state [y0]. The rewrite of the continuation
   is found in the upwards environment ([rw]); the parameters that it
   does not keep and that the handler names are bound as phantoms;
   the parameters that it keeps are the invariant ones ([cont_inv])
   and the variant ones ([variant]); the handler is made with the
   variant ones ([ch]); [re_h1], [no_h] and [cm_h] are the three other
   fields of the record of the handler rebuilt. Lines 1149 to 1184. *)
Definition rec_up_exit_station (cont : Continuation.Map.key) (ic : bool) (re_h
    : REt) (uacc_h : UAt) (q : nat) (y0 : ocaml_state) (rw :
    decl.Apply_cont_rewrite.t) (cont_inv : BPs) (variant : BPs) (ch :
    Simplify_import.RE.Continuation_handler.t) (re_h1 : REt) (no_h : NOt)
    (cm_h : CMt) (uacc_x : UAt) (y1 : ocaml_state) : Prop :=
  exists v1 v2 v3 s1 v4 s2 s3 v5 s4 v6 s5 s6 v7 s7 s8 v8 s9 s10 v9 s11,
    run (LCu.add_lets_around_handler cont false uacc_h re_h) q y0 = Returned
       (T4 v1 v2 v3 cm_h) s1
    /\ run (Simplify_import.UA.uenv v2) q s1 = Returned v4 s2
    /\ run (Simplify_import.UE.find_apply_cont_rewrite v4 cont) q s2 =
       Returned (Some rw) s3
    /\ run (decl.Apply_cont_rewrite.get_unused_params rw) q s3 = Returned v5
       s4
    /\ run (Bound_parameters.filter (fun param : Bound_parameter.t => let!
       tmp2 := Simplify_import.BP.var param in Simplify_import.NO.mem_var v3
       tmp2) v5) q s4 = Returned v6 s5
    /\ run (LCu.add_phantom_params_bindings v2 v1 v6) q s5 = Returned (re_h1,
       uacc_x) s6
    /\ run (LCu.remove_params v6 v3) q s6 = Returned v7 s7
    /\ run (decl.Apply_cont_rewrite.get_used_params rw) q s7 = Returned
       (cont_inv, variant) s8
    /\ run (Simplify_import.UA.are_rebuilding_terms uacc_x) q s8 = Returned v8
       s9
    /\ run (Simplify_import.RE.Continuation_handler.create v8 variant re_h1 v7
       false ic) q s9 = Returned ch s10
    /\ run (LCu.remove_params variant v7) q s10 = Returned v9 s11
    /\ run (LCu.remove_params cont_inv v9) q s11 = Returned no_h y1.

(* FROM THE CONTINUATION OF THE LOOP TO THE REBUILDING OF THE BODY, on
   the accumulator [uacc_k]: two computations at the fuel [m] from the
   state [w0]: the accumulator is cleared of its name occurrences and
   of its cost metrics ([uacc_b]). Lines 821 and 822. *)
Definition rec_up_body_station (uacc_k : UAt) (m : nat) (w0 : ocaml_state)
    (uacc_b : UAt) (w : ocaml_state) : Prop :=
  exists v1 s1,
    run (Simplify_import.UA.clear_name_occurrences uacc_k) m w0 = Returned v1
       s1
    /\ run (Simplify_import.UA.clear_cost_metrics v1) m s1 = Returned uacc_b
       w.

(* TO THE END, from the callback of the body's rebuilding on the
   rebuilt body [re_b] and the accumulator [uacc_e0]: fifteen
   computations at the fuel [p] from the state [x0]. The recursive
   [Let_cont] is made of the invariant parameters, the handlers
   rebuilt and the body ([re_e]); the name occurrences of the
   handlers are added and the continuations of the group taken out;
   the cost metrics are added; then the name occurrences, the cost
   metrics and the upwards environment that the accumulator had at
   the start ([no1], [cm1], [ue1]) are put back ([uacc_e]). Lines 649
   and 650, 764 to 801, and 666 to 678. *)
Definition rec_up_end_station (ip : BPs) (rebuilt : Continuation.Lmap.t
    LCu.rebuilt_handler) (no1 : NOt) (cm1 : CMt) (ue1 : UEt) (re_b : REt)
    (uacc_e0 : UAt) (p : nat) (x0 : ocaml_state) (re_e : REt) (uacc_e : UAt)
    (x : ocaml_state) : Prop :=
  exists v1 s1 v2 s2 v3 s3 v4 s4 s5 v5 s6 v6 s7 v7 s8 v8 s9 v9 s10 v10 s11 v11
    s12 v12 s13 v13 s14,
    run (Simplify_import.UA.name_occurrences uacc_e0) p x0 = Returned v1 s1
    /\ run (Simplify_import.UA.cost_metrics uacc_e0) p s1 = Returned v2 s2
    /\ run (Continuation.Lmap.map (fun handler : LCu.rebuilt_handler => ret
       (LCu.handler handler)) rebuilt) p s2 = Returned v3 s3
    /\ run (Simplify_import.UA.are_rebuilding_terms uacc_e0) p s3 = Returned
       v4 s4
    /\ run (Simplify_import.RE.create_recursive_let_cont v4 ip v3 re_b) p s4 =
       Returned re_e s5
    /\ run (Continuation.Lmap.fold (fun (_ : Kc) (handler :
       LCu.rebuilt_handler) (name_occurrences : NOt) => let! tmp1 :=
       Simplify_import.NO.increase_counts (LCu.name_occurrences_of_handler
       handler) in Simplify_import.NO.union name_occurrences tmp1) rebuilt v1)
       p s5 = Returned v5 s6
    /\ run (Continuation.Lmap.fold (fun (cont : Kc) (_ : LCu.rebuilt_handler)
       (name_occurrences : NOt) => Simplify_import.NO.remove_continuation
       name_occurrences cont) rebuilt v5) p s6 = Returned v6 s7
    /\ run (Continuation.Lmap.fold (fun (_ : Kc) (handler :
       LCu.rebuilt_handler) (cost_metrics : CMt) => Cost_metrics.op_plus
       cost_metrics (LCu.cost_metrics_of_handler handler)) rebuilt
       Cost_metrics.zero) p s7 = Returned v7 s8
    /\ run (Cost_metrics.increase_due_to_let_cont_recursive v7) p s8 =
       Returned v8 s9
    /\ run (Cost_metrics.op_plus v8 v2) p s9 = Returned v9 s10
    /\ run (Name_occurrences.union v6 no1) p s10 = Returned v10 s11
    /\ run (Simplify_import.UA.with_name_occurrences uacc_e0 v10) p s11 =
       Returned v11 s12
    /\ run (Cost_metrics.op_plus v9 cm1) p s12 = Returned v12 s13
    /\ run (Simplify_import.UA.with_cost_metrics v12 v11) p s13 = Returned v13
       s14
    /\ run (Simplify_import.UA.with_uenv v13 ue1) p s14 = Returned uacc_e x.

(* FROM THE HANDLER REBUILT TO THE NEXT CALL OF THE LOOP, from the
   state [y1]: where there were no invariant parameters yet, those of
   this handler are the invariant parameters; where there were some,
   [Bound_parameters.equal] of them and those of this handler answers
   true (the text raises a fatal error otherwise), and they stay.
   Then the handler rebuilt is added to those rebuilt. Lines 1275 to
   1292. *)
Definition rec_up_next_station (inv : option BPs) (cont_inv : BPs)
    (cont : Kc) (rh : LCu.rebuilt_handler)
    (rebuilt : KLu.t LCu.rebuilt_handler) (q : nat) (y1 : ocaml_state)
    (inv1 : option BPs) (rebuilt1 : KLu.t LCu.rebuilt_handler)
    (y : ocaml_state) : Prop :=
  (inv = None
   /\ inv1 = Some cont_inv
   /\ run (KLu.add cont rh rebuilt) q y1 = Returned rebuilt1 y)
  \/ exists (ip0 : BPs) (s1 : ocaml_state),
       inv = Some ip0
       /\ inv1 = Some ip0
       /\ run (BPsu.equal ip0 cont_inv) q y1 = Returned true s1
       /\ run (KLu.add cont rh rebuilt) q s1 = Returned rebuilt1 y.

(* THE LOOP HAS NO HANDLER LEFT: two computations at the fuel [p] from
   the state [x0]. No binding remains; [Option.get] of the invariant
   parameters so far answers [ip]. Lines 1263 and 1266. *)
Definition rec_up_last_station
    (remaining : KMu.t SEu.simplified_handler_) (inv : option BPs) (p : nat)
    (x0 : ocaml_state) (ip : BPs) (x2 : ocaml_state) : Prop :=
  exists s1 : ocaml_state,
    run (KMu.min_binding_opt remaining) p x0 = Returned None s1
    /\ run (Option.get inv) p s1 = Returned ip x2.

(* ======================================================================== *)
(* 3. The statement                                                         *)
(* ======================================================================== *)

(* THE CALLS OF THE WAY UP OF A RECURSIVE [Let_cont], IN ONE
   STATEMENT. *)
Definition rebuild_let_cont_recursive_calls_statement : Prop :=
  forall (X : expr_readings) (f : fuel) (se : SEt) (uacc : UAt)
    (after_rebuild : ar_type) (n : nat) (s : ocaml_state) (out : REt * UAt)
    (s' : ocaml_state) (rest : SEu.simplified_lets_and_let_conts_)
    (t : SEu.simplified_terminator_)
    (r : SimplifyPort.decl.Removed_operations.t) (c : bool)
    (at_unit_toplevel : bool) (hsmap : KMu.t SEu.simplified_handler_)
    (original_invariant_params invariant_extra_params : BPs) (se_b : SEt),
    simplified_eliminator X ->
    let_cont_eliminators ->
    rebuild_let_cont_text ->
    simplified_handler_made ->
    se_parts X se
    = (SEu.Simplified_let_cont
         (one_recursive_group at_unit_toplevel hsmap
            original_invariant_params invariant_extra_params)
         rest,
       t, r, c) ->
    se_parts X se_b = (rest, t, r, c) ->
    run (SimplifyPort.Simplify_expr.rebuild_expr f se uacc after_rebuild) n s
    = Returned out s' ->
    exists (g g0 : fuel) (no1 : NOt) (cm1 : CMt) (ue1 : UEt) (uacc_r : UAt)
      (v : ocaml_state) (LOOP : up_loop_type) (K : up_k_type),
      f = More (More g)
      /\ rec_up_prefix_station uacc original_invariant_params hsmap n s no1
           cm1 ue1 uacc_r v
      /\ run (LOOP g0 uacc_r None hsmap KLu.empty K) n v = Returned out s'
      /\ (forall (fl : fuel) (uacc_l : UAt) (inv : option BPs)
            (remaining : KMu.t SEu.simplified_handler_)
            (rebuilt : KLu.t LCu.rebuilt_handler) (k : up_k_type) (p : nat)
            (x0 : ocaml_state) (r2 : REt * UAt) (t2 : ocaml_state),
            run (LOOP fl uacc_l inv remaining rebuilt k) p x0
            = Returned r2 t2 ->
            exists g' : fuel,
              fl = More g'
              /\ ((exists (cont : Kc) (params : BPs) (sh : SEt)
                     (ie ic : bool) (epa iepa : EPAt) (rids : RIDs)
                     (remaining1 : KMu.t SEu.simplified_handler_)
                     (x1 : ocaml_state) (uacc2 : UAt) (x2 : ocaml_state)
                     (cbh : ar_type),
                     rec_up_pick_station remaining p x0 cont params sh ie ic
                       epa iepa rids remaining1 x1
                     /\ rec_up_enter_station uacc_l p x1 uacc2 x2
                     /\ run
                          (SimplifyPort.Simplify_expr.rebuild_expr g sh uacc2
                             cbh)
                          p x2
                        = Returned r2 t2
                     /\ forall (re_h : REt) (uacc_h : UAt) (q : nat)
                          (y0 : ocaml_state) (r3 : REt * UAt)
                          (t3 : ocaml_state),
                          run (cbh re_h uacc_h) q y0 = Returned r3 t3 ->
                          exists (rw : ACRu.t) (cont_inv variant : BPs)
                            (ch : REu.Continuation_handler.t) (re_h1 : REt)
                            (no_h : NOt) (cm_h : CMt) (uacc_x : UAt)
                            (y1 : ocaml_state) (inv1 : option BPs)
                            (rebuilt1 : KLu.t LCu.rebuilt_handler)
                            (y : ocaml_state),
                            rec_up_exit_station cont ic re_h uacc_h q y0 rw
                              cont_inv variant ch re_h1 no_h cm_h uacc_x y1
                            /\ rec_up_next_station inv cont_inv cont
                                 (rec_up_rebuilt ch re_h1 no_h cm_h) rebuilt
                                 q y1 inv1 rebuilt1 y
                            /\ run
                                 (LOOP g' uacc_x inv1 remaining1 rebuilt1 k)
                                 q y
                               = Returned r3 t3)
                  \/ exists (ip : BPs) (x2 : ocaml_state),
                       rec_up_last_station remaining inv p x0 ip x2
                       /\ run (k ip rebuilt uacc_l) p x2 = Returned r2 t2))
      /\ forall (ip : BPs) (rebuilt : KLu.t LCu.rebuilt_handler)
           (uacc_k : UAt) (m : nat) (w0 : ocaml_state) (r1 : REt * UAt)
           (t1 : ocaml_state),
           run (K ip rebuilt uacc_k) m w0 = Returned r1 t1 ->
           exists (uacc_b : UAt) (w : ocaml_state) (cb2 : ar_type),
             rec_up_body_station uacc_k m w0 uacc_b w
             /\ run
                  (SimplifyPort.Simplify_expr.rebuild_expr (More g) se_b
                     uacc_b cb2)
                  m w
                = Returned r1 t1
             /\ forall (re_b : REt) (uacc_e0 : UAt) (p : nat)
                  (x0 : ocaml_state) (r2 : REt * UAt) (t2 : ocaml_state),
                  run (cb2 re_b uacc_e0) p x0 = Returned r2 t2 ->
                  exists (re_e : REt) (uacc_e : UAt) (x : ocaml_state),
                    rec_up_end_station ip rebuilt no1 cm1 ue1 re_b uacc_e0 p
                      x0 re_e uacc_e x
                    /\ run (after_rebuild re_e uacc_e) p x = Returned r2 t2.
