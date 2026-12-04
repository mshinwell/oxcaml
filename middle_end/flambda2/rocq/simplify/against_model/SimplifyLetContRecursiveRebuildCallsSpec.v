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

(* The theorem here, proved in SimplifyLetContRecursiveRebuildCallsProofs.v,
   is about the way up of a [Let_cont] of one recursive group: the calls
   that the Rocq text of Simplify makes from [rebuild_expr] (Simplify_expr.v)
   on such a [Let_cont] to the call of the [after_rebuild] given. README.md
   explains the terms way up, fuel and Rocq text of Simplify.

   A station is a sequence of calls of the text, each of which returns from
   the state where the one before ended. Where [rebuild_expr] at the fuel
   [f] returns on [se], [f] is at least two, the calls of
   [rec_up_prefix_station] return, and some loop [LOOP] on the handlers,
   with the continuation [K], returns what [rebuild_expr] returned. Where
   [LOOP] returns with any continuation [k], either it takes a handler and
   [rebuild_expr] at two units less than [f] returns on that handler what
   [LOOP] returned, with a callback; where that callback returns, [LOOP] at
   one unit less of its own fuel returns what the callback returned. Or no
   handler remains, and [k] returns what [LOOP] returned. Where [K]
   returns, [rebuild_expr] at one unit less than [f] returns on [se_b] what
   [K] returned, with a callback; where that callback returns, the calls of
   [rec_up_end_station] return and the [after_rebuild] given returns what
   the callback returned.

   The theorem assumes [simplified_eliminator] (SimplifyExprFormsSpec.v),
   [let_cont_eliminators] and [rebuild_let_cont_text]
   (SimplifyLetContRebuildCallsSpec.v) and [simplified_handler_made] below,
   none of them proved. The lines cited are of Simplify_let_cont_expr.v. *)

From Stdlib Require Import ZArith List Bool.
From Simplify Require Import Port_monad Kit_laws.
Require Simplify.Simplify_expr Simplify.Simplify_let_cont_expr.
From Simplify.decl Require Apply_cont_rewrite Apply_cont_rewrite_id
  Are_rebuilding_terms Bound_parameter Bound_parameters Continuation
  Continuation_extra_params_and_args Cost_metrics Name_occurrences
  Num_occurrences Rebuilt_expr Simplified_expr Simplify_common
  Simplify_let_cont_expr Upwards_acc Upwards_env.
From SimplifyAgainstModel Require Import SimplifyExprFormsSpec
  SimplifyLetContRebuildCallsSpec.
Import ListNotations.

Module KMu := Simplify.decl.Continuation.Map.
Module KLu := Simplify.decl.Continuation.Lmap.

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
(* 1. The claim, the types of the loop, and a record that the text makes    *)
(* ======================================================================== *)

(* Every simplified handler is what [SEu.mk_simplified_handler_] makes of
   seven parts. Evidence: decl/Simplified_expr.v, where the type is the
   compiler's record and the maker is extracted as the record of its
   arguments. *)
Definition simplified_handler_made : Prop :=
  forall h : SEu.simplified_handler_,
    exists (params : BPs) (sh : SEt) (ie ic : bool) (epa iepa : EPAt)
      (rids : RIDs),
      h = SEu.mk_simplified_handler_ params sh ie ic epa iepa rids.

(* The type of the continuation of the loop, which takes the invariant
   parameters, the handlers rebuilt and the accumulator. *)
Definition up_k_type : Type :=
  BPs -> KLu.t LCu.rebuilt_handler -> UAt -> M (REt * UAt).

(* The type of the local loop of the arm of a recursive group of
   [rebuild_continuation_handlers_loop]. It takes its fuel, the accumulator,
   the invariant parameters so far, the handlers that remain, the handlers
   rebuilt and its continuation. *)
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

(* The handlers of a [Let_cont] of one recursive group, as the maker makes
   them. *)
Definition one_recursive_group (at_unit_toplevel : bool)
    (hsmap : KMu.t SEu.simplified_handler_)
    (original_invariant_params invariant_extra_params : BPs)
    : SEu.simplified_let_cont_handlers :=
  SEu.mk_simplified_let_cont_handlers at_unit_toplevel [SEu.Recursive hsmap]
    original_invariant_params invariant_extra_params.

(* ======================================================================== *)
(* 2. The stations                                                          *)
(* ======================================================================== *)

(* These are the calls before the loop, at the fuel [n] from the state [s]
   (lines 1341 to 1343 and 1237 to 1248). The first three fetch the name
   occurrences [no1], the cost metrics [cm1] and the upwards environment
   [ue1] of [uacc]; the fourth is the fold that makes the rewrites of the
   continuations of the group and enters them, giving [uacc_r]. *)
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

(* At the fuel [p] from the state [x0], the lookup of the least binding of
   [remaining] returns [cont] and a handler made of seven parts, and the
   removal of [cont] returns [remaining1] (lines 1263 and 1270). *)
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

(* Before the handler is rebuilt, from the state [x1] (lines 1137 and 1138):
   the cost metrics and then the name occurrences of [uacc_l] are cleared,
   giving [uacc2]. *)
Definition rec_up_enter_station (uacc_l : UAt) (p : nat) (x1 : ocaml_state)
    (uacc2 : UAt) (x2 : ocaml_state) : Prop :=
  exists v1 s1,
    run (Simplify_import.UA.clear_cost_metrics uacc_l) p x1 = Returned v1 s1
    /\ run (Simplify_import.UA.clear_name_occurrences v1) p s1 = Returned
       uacc2 x2.

(* These calls follow the rebuilding of the handler, on the rebuilt handler
   [re_h] and the accumulator [uacc_h], at the fuel [q] from the state [y0]
   (lines 1149 to 1184). The rewrite [rw] of [cont] is found in the upwards
   environment. The call of [add_phantom_params_bindings] takes the
   parameters that [rw] does not keep and whose variables occur in the name
   occurrences that [add_lets_around_handler] returns. [rw] keeps the
   invariant parameters [cont_inv] and the variant ones [variant], and [ch]
   is the handler made with [variant]. [re_h1], [no_h] and [cm_h] are the
   other fields of the handler rebuilt. *)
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

(* From the continuation of the loop to the rebuilding of the body, at the
   fuel [m] from the state [w0] (lines 821 and 822): the name occurrences
   and then the cost metrics of [uacc_k] are cleared, giving [uacc_b]. *)
Definition rec_up_body_station (uacc_k : UAt) (m : nat) (w0 : ocaml_state)
    (uacc_b : UAt) (w : ocaml_state) : Prop :=
  exists v1 s1,
    run (Simplify_import.UA.clear_name_occurrences uacc_k) m w0 = Returned v1
       s1
    /\ run (Simplify_import.UA.clear_cost_metrics v1) m s1 = Returned uacc_b
       w.

(* These calls end the way up, on the rebuilt body [re_b] and the
   accumulator [uacc_e0], at the fuel [p] from the state [x0] (lines 649 and
   650, 764 to 801, and 666 to 678). The recursive [Let_cont] [re_e] is
   made of [ip], the handlers rebuilt and [re_b]. The name occurrences and
   the cost metrics of the handlers are added to those of the body, and the
   continuations of the group are removed from the name occurrences. Then
   [no1] and [cm1] are added back and [ue1] is put back, giving [uacc_e]. *)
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

(* From the handler rebuilt to the next call of the loop, from the state
   [y1] (lines 1275 to 1292). If [inv] is [None], [inv1] is [Some cont_inv].
   If [inv] is [Some ip0], [inv1] is [inv] and [Bound_parameters.equal]
   answers true on [ip0] and [cont_inv]; the text raises a fatal error
   otherwise. Then the addition of [rh] to [rebuilt] returns [rebuilt1]. *)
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

(* At the fuel [p] from the state [x0], the lookup of the least binding of
   [remaining] returns [None], and [Option.get] of [inv] returns [ip] (lines
   1263 and 1266). *)
Definition rec_up_last_station
    (remaining : KMu.t SEu.simplified_handler_) (inv : option BPs) (p : nat)
    (x0 : ocaml_state) (ip : BPs) (x2 : ocaml_state) : Prop :=
  exists s1 : ocaml_state,
    run (KMu.min_binding_opt remaining) p x0 = Returned None s1
    /\ run (Option.get inv) p s1 = Returned ip x2.

(* ======================================================================== *)
(* 3. The statement                                                         *)
(* ======================================================================== *)

(* The calls of the way up of a [Let_cont] of one recursive group. The text
   rebuilds the body by the local function of [rebuild_expr] on the rest of
   [se]; the statement writes this as [rebuild_expr] on [se_b], whose parts
   are the rest, [t], [r] and [c]. *)
Definition rebuild_let_cont_recursive_calls_statement : Prop :=
  forall (X : expr_readings) (f : fuel) (se : SEt) (uacc : UAt)
    (after_rebuild : ar_type) (n : nat) (s : ocaml_state) (out : REt * UAt)
    (s' : ocaml_state) (rest : SEu.simplified_lets_and_let_conts_)
    (t : SEu.simplified_terminator_)
    (r : Simplify.decl.Removed_operations.t) (c : bool)
    (at_unit_toplevel : bool) (hsmap : KMu.t SEu.simplified_handler_)
    (original_invariant_params invariant_extra_params : BPs) (se_b : SEt),
    simplified_eliminator X ->
    let_cont_eliminators ->
    rebuild_let_cont_text ->
    simplified_handler_made ->
    (* CR-someday mshinwell: This premise leaves out a [Let_cont] of several
       groups and one of a group that is not recursive. *)
    se_parts X se
    = (SEu.Simplified_let_cont
         (one_recursive_group at_unit_toplevel hsmap
            original_invariant_params invariant_extra_params)
         rest,
       t, r, c) ->
    se_parts X se_b = (rest, t, r, c) ->
    run (Simplify.Simplify_expr.rebuild_expr f se uacc after_rebuild) n s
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
                          (Simplify.Simplify_expr.rebuild_expr g sh uacc2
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
                  (Simplify.Simplify_expr.rebuild_expr (More g) se_b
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
