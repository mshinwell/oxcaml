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

(* CR mshinwell: the nine definitions of the stations ([rec_prefix_station]
   to [rec_end_station]) say calls of the bodies of [simplify_let_cont],
   [split_recursive_let_cont], [simplify_let_cont0],
   [after_downwards_traversal_of_body], [simplify_handlers],
   [simplify_recursive_handlers], [simplify_single_recursive_handler],
   [simplify_handler], [after_downwards_traversal_of_body_and_handlers]
   and [specialize_continuation_if_needed] of Simplify_let_cont_expr.v
   in the order of that text, each applied to the values that the
   calls before it answered; seven sub-expressions of that text are
   written out inside them (four functions given to a declared
   function, two conditionals, one sequence under [and_then]), and
   two definitions make the records that the text makes ([rec_data],
   [rec_rebuild]). That file follows
   middle_end/flambda2/simplify/simplify_let_cont_expr.ml (Git blob
   1e6776fc47b1065bac6f7441cda8d138509731a2), a file under the
   compiler's licence (LGPL-2.1 with the special exception on linking,
   the file LICENSE at the root of this repository). The head above
   is the MIT head of this folder. Which notice should this file
   carry: the donor's head, this one, or both with separately scoped
   notices? *)

(* THE WAY DOWN OF A RECURSIVE [Let_cont]: THE CALLS THAT THE TEXT
   MAKES, from the text of [simplify_let_cont] (Simplify_let_cont_expr.v
   of the Rocq text) on a recursive [Let_cont] to the call of the
   [down_to_up] given. Proved:
   SimplifyLetContRecursiveCallsProofs.v.

   NO FACT OF THE STATES AND NO READING OF THE MODEL: the statements
   have no record of states. Each says, of computations of the text,
   that each RETURNED, at one execution fuel, from the state where the
   one before ended. One way, of normal returns; nothing of a raise or
   of a run out of fuel; no converse.

   THE PATH, in the order of the text.
   1. TO THE BODY ([rec_prefix_station], twenty-one computations;
      [rec_body_station], six): the handlers are opened and made a
      recursive group; the scopes and the costs of the environment are
      set as for every [Let_cont]; the arities of the continuations
      are recorded. Then the simplifier is called on the body, with a
      callback of the text.
   2. FROM THE BODY TO THE LOOP ([rec_handlers_station], twenty-three
      computations), wherever that callback returns: the uses of the
      continuations of the group in the body are read; the environment
      common to the handlers is made by [prepare_dacc_for_handlers]
      (ONE computation here: its text is not stepped through). Then
      the loop of [simplify_recursive_handlers] is called on the
      continuations that the body uses.
   3. ONE TURN OF THE LOOP, wherever the loop is called. The loop
      takes the least continuation of the set that it is given.
      - WHERE THERE IS ONE ([rec_pick_station], three computations;
        [rec_enter_station], twenty-one): the handler's environment is
        the common one with the handler's parameters AT UNKNOWN TYPES;
        the simplifier is called on the handler's term, with a
        callback of the text; wherever that callback returns
        ([rec_exit_station], seven computations; [rec_next_station],
        six), the continuations of the group that the handler uses and
        that are not simplified yet are added to the set, and THE LOOP
        IS CALLED AGAIN, one unit of its fuel lower.
      - WHERE THERE IS NONE ([rec_end_prefix_station], three
        computations; [not_specialized], one or three;
        [rec_end_station], nine): the simplified expression of the
        [Let_cont] is made of the handlers simplified (sorted by
        [sort_handlers], ONE computation here), and the [down_to_up]
        given is called.

   THE CALLBACKS AND THE LOOP ARE THOSE OF THE TEXT, AND ARE NOT
   WRITTEN OUT: the statement says that there are two callbacks and a
   loop function with which the calls returned the same, and what
   holds wherever each returns. In the proof each is the closure that
   the text has there.

   TWO STATEMENTS.
   - [simplify_single_recursive_handler_calls_statement]: the calls of
     [simplify_single_recursive_handler] to the simplifier on the
     handler's term, and from the callback of that call to the
     continuation given, WHICH IS ANY FUNCTION.
   - [simplify_let_cont_recursive_calls_statement]: the whole path.

   THE PREMISES.
   - A CLAIM, ASSUMED ([create_recursive_answers_constructor]): where
     the declared [Original_handlers.create_recursive] returns, it
     answers the constructor [Recursive] of its four arguments.
   - FOUR CONDITIONS THAT SELECT ONE BRANCH OF THE RUN, each at the
     actual call: the replay answers [Still_recording]
     ([still_recording_at]); the accumulator after the body is not
     lifting a continuation out ([not_lifting_out_at]); no
     continuation was lifted after the handlers
     ([no_lifted_continuation_at]); where the group has one
     simplified handler, it is not to be specialized
     ([no_specialization_at]).
   LEFT OUT: a run in which one of the four fails; the text of
   [prepare_dacc_for_handlers] and of [sort_handlers]; everything of
   the way up.

   THE FUEL. The callback of the body holds the fuel of the run of
   the outer call, read by the text before the body goes down; the
   functions from that callback to the loop each take one unit of it.
   The statement says of the loop's fuel only that each turn takes
   one unit ([fl = More g']) and that the next call is at the rest.

   THE NAMES IN THE STATIONS: a value that only the station reads is
   [v1], [v2], ...; a state inside it is [s1], [s2], .... The stations
   were made from the hypotheses of the proof by a script; the proof
   checks each against the text.

   THE LINES are of Simplify_let_cont_expr.v of the Rocq text:
   [simplify_let_cont] 2722, [split_recursive_let_cont] 319,
   [simplify_let_cont0] 2542, [after_downwards_traversal_of_body]
   2461, [simplify_handlers] 2257 (its arm of a recursive group from
   2400), [simplify_recursive_handlers] 2167,
   [simplify_single_recursive_handler] 2089, [simplify_handler] 2049,
   [after_downwards_traversal_of_body_and_handlers] 1809,
   [specialize_continuation_if_needed] 1730. *)

From Stdlib Require Import ZArith List Bool.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.Simplify_expr SimplifyPort.Simplify_let_cont_expr.
From SimplifyPort.decl Require Simplify_common Downwards_acc Flambda
  Simplified_expr.
Import ListNotations.

Module LCx := SimplifyPort.Simplify_let_cont_expr.
Module OHx := SimplifyPort.decl.Original_handlers.
Module ORHx := SimplifyPort.decl.One_recursive_handler.
Module RHx := SimplifyPort.decl.Replay_history.
Module ALCx := SimplifyPort.decl.Are_lifting_conts.
Module DAx := SimplifyPort.decl.Downwards_acc.
Module KSx := SimplifyPort.decl.Continuation.Set_.
Module KMx := SimplifyPort.decl.Continuation.Map.

Local Abbreviation DAt := SimplifyPort.decl.Downwards_acc.t.
Local Abbreviation DEt := SimplifyPort.decl.Downwards_env.t.
Local Abbreviation SEt := SimplifyPort.decl.Simplified_expr.t.
Local Abbreviation FlE := SimplifyPort.decl.Flambda.Expr.t.
Local Abbreviation Kc := SimplifyPort.decl.Continuation.t.
Local Abbreviation BPs := SimplifyPort.decl.Bound_parameters.t.
Local Abbreviation LCSt := SimplifyPort.decl.Lifted_constant_state.t.
Local Abbreviation CUEt := SimplifyPort.decl.Continuation_uses_env.t.
Local Abbreviation EPAt :=
  SimplifyPort.decl.Continuation_extra_params_and_args.t.
Local Abbreviation ORHs := (SimplifyPort.decl.Continuation.Lmap.t ORHx.t).
Local Abbreviation HADT := LCx.handler_after_downwards_traversal.
Local Abbreviation UDt :=
  SimplifyPort.decl.Unbox_continuation_params.Decisions.t.
Local Abbreviation dtu_type :=
  (SimplifyPort.decl.Simplify_common.down_to_up SEt).

(* The type of the loop of [simplify_recursive_handlers]: its fuel,
   the constants lifted after the fork, the uses so far, the
   continuations to simplify, those simplified, the handlers
   simplified, the accumulator. *)
Definition loop_type : Type :=
  fuel -> LCSt -> CUEt -> KSx.t -> KSx.t -> KMx.t HADT -> DAt ->
  M (SEt * DAt).

(* ======================================================================== *)
(* 1. The claim, and three values that the text makes                       *)
(* ======================================================================== *)

(* A CLAIM, ASSUMED. Where the declared
   [Original_handlers.create_recursive] returns, it answers the
   constructor [Recursive] of its four arguments. Read:
   decl/Original_handlers.v, where the type is the compiler's
   (private) variant and the function is a declaration. *)
Definition create_recursive_answers_constructor : Prop :=
  forall (ip : BPs) (lp : SimplifyPort.decl.Lifted_cont_params.t)
    (chs : ORHs) (cbl : bool) (n : nat) (s : ocaml_state) (oh : OHx.t)
    (s' : ocaml_state),
    run (OHx.create_recursive ip lp chs cbl) n s = Returned oh s' ->
    oh = OHx.Recursive ip lp chs cbl.

(* The recursive group that the text makes of the handlers opened: no
   lifted parameter, and it can be lifted. *)
Definition rec_handlers (ip : BPs) (chs : ORHs) : OHx.t :=
  OHx.Recursive ip SimplifyPort.decl.Lifted_cont_params.empty chs true.

(* The record that the text makes where the loop has no continuation
   left (lines 2209 to 2222). *)
Definition rec_data (dj : DEt) (plc : LCSt) (ip : BPs) (chs : ORHs)
    (cue_b : CUEt) (dacc_c : DAt) (se_b : SEt) (cue : CUEt)
    (consts_b c : LCSt) (iepa : EPAt) (hs : KMx.t HADT)
    : LCx.after_downwards_traversal_of_body_and_handlers_data :=
  {| LCx.after_downwards_traversal_of_body_ :=
       {| LCx.denv_for_join := dj; LCx.prior_lifted_constants := plc;
          LCx.handlers__ := rec_handlers ip chs |};
     LCx.cont_uses_env_after_body := cue_b;
     LCx.dacc_after_body := dacc_c;
     LCx.simplified_body := se_b;
     LCx.cont_uses_env := cue;
     LCx.at_unit_toplevel := false;
     LCx.consts_lifted_during_body := consts_b;
     LCx.consts_lifted_after_fork := c;
     LCx.lifted_params := SimplifyPort.decl.Lifted_cont_params.empty;
     LCx.invariant_params := ip;
     LCx.invariant_extra_params_and_args := iepa;
     LCx.handlers := hs |}.

(* The record that the text makes of a handler simplified (lines 2152
   to 2159). *)
Definition rec_rebuild (hp : BPs) (hh : FlE) (hc : bool) (se_h : SEt)
    (cold : bool) (used1 : KSx.t) (decisions : UDt) : HADT :=
  {| LCx.original :=
       LCx.Rec
         {| ORHx.params := hp; ORHx.handler := hh; ORHx.is_cold := hc |};
     LCx.params := hp;
     LCx.simplified_handler := se_h;
     LCx.is_exn_handler := false;
     LCx.is_cold := cold;
     LCx.continuations_used := used1;
     LCx.unbox_decisions := decisions;
     LCx.extra_params_and_args :=
       SimplifyPort.decl.Continuation_extra_params_and_args.empty |}.

(* ======================================================================== *)
(* 2. The stations                                                          *)
(* ======================================================================== *)

(* TO THE REPLAY: twenty-one computations at the fuel [n] from the
   state [s], each from the state where the one before ended. The
   handlers are opened ([ip]: the invariant parameters; [body]) and
   made one group ([chs]); the lifted constants are taken out of the
   accumulator ([dacc1], [plc]); the environment of the join ([dj])
   and that of the body ([denv_b]) are made; the replay history of
   the environment of the body is read ([rh]). *)
Definition rec_prefix_station (dacc : decl.Downwards_acc.t) (handlers :
    Flambda.Recursive_let_cont_handlers.t) (n : nat) (s : ocaml_state) (ip :
    Bound_parameters.t) (body : Flambda.expr) (chs : Continuation.Lmap.t
    decl.One_recursive_handler.t) (dacc1 : Simplify_import.DA.t) (plc :
    decl.Lifted_constant_state.t) (cbl : bool) (dj : Simplify_import.DE.t)
    (denv_b : Simplify_import.DE.t) (rh : decl.Replay_history.t) (v :
    ocaml_state) : Prop :=
  exists v1 s1 v2 s2 v3 s3 v4 s4 s5 s6 s7 v5 s8 v6 s9 s10 s11 v7 s12 v8 s13 v9
    s14 v10 s15 v11 s16 v12 s17 v13 s18 v14 s19 s20,
    run (Simplify_import.Recursive_let_cont_handlers.pattern_match handlers
       (fun (invariant_params : Bound_parameters.t) (body : Flambda.expr)
       (rec_handlers : Flambda.Continuation_handlers.t) => ret (T3
       invariant_params body rec_handlers))) n s = Returned (T3 ip body v1) s1
    /\ run (Simplify_import.Continuation_handlers.contains_exn_handler v1) n
       s1 = Returned v2 s2
    /\ run (assert_ (negb v2)) n s2 = Returned v3 s3
    /\ run (Simplify_import.Continuation_handlers.to_map v1) n s3 = Returned
       v4 s4
    /\ run (Continuation.Lmap.map (fun handler : Simplify_import.CH.t => let!
       is_cold := Simplify_import.CH.is_cold handler in
       Simplify_import.CH.pattern_match handler (fun (params :
       Bound_parameters.t) (handler0 : Flambda.expr) =>
       decl.One_recursive_handler.create params handler0 is_cold)) v4) n s4 =
       Returned chs s5
    /\ run (decl.Original_handlers.create_recursive ip
       decl.Lifted_cont_params.empty chs true) n s5 = Returned (rec_handlers
       ip chs) s6
    /\ run (Simplify_import.DA.get_and_clear_lifted_constants dacc) n s6 =
       Returned (dacc1, plc) s7
    /\ run (Simplify_import.DA.denv dacc1) n s7 = Returned v5 s8
    /\ run (decl.Original_handlers.can_be_lifted (rec_handlers ip chs)) n s8 =
       Returned v6 s9
    /\ run (and_then v6 (let! tmp2 :=
       Simplify_import.DE.has_seen_a_non_liftable_continuation v5 in ret (negb
       tmp2))) n s9 = Returned cbl s10
    /\ run (Simplify_import.DE.increment_continuation_scope v5) n s10 =
       Returned dj s11
    /\ run (Simplify_import.DE.increment_continuation_scope dj) n s11 =
       Returned v7 s12
    /\ run (Simplify_import.DE.variables_defined_in_current_continuation v7) n
       s12 = Returned v8 s13
    /\ run (decl.Lifted_cont_params.length v8) n s13 = Returned v9 s14
    /\ run (decl.Original_handlers.bound_continuations (rec_handlers ip chs))
       n s14 = Returned v10 s15
    /\ run (Simplify_import.DE.define_continuations cbl v7 v10) n s15 =
       Returned v11 s16
    /\ run (Simplify_import.DE.add_lifting_cost v9 v11) n s16 = Returned v12
       s17
    /\ run (decl.Original_handlers.can_be_lifted (rec_handlers ip chs)) n s17
       = Returned v13 s18
    /\ run (papp2 decl.Specialization_cost.add_continuations v13 (rec_handlers
       ip chs)) n s18 = Returned v14 s19
    /\ run (Simplify_import.DE.map_specialization_cost v14 v12) n s19 =
       Returned denv_b s20
    /\ run (Simplify_import.DE.replay_history denv_b) n s20 = Returned rh v.

(* FROM THE REPLAY TO THE BODY: six computations from the state [v].
   The replay answers [Still_recording]; the environment of the body
   and the arities of the group are put in the accumulator
   ([dacc_b]). *)
Definition rec_body_station (ip : Bound_parameters.t) (chs :
    Continuation.Lmap.t decl.One_recursive_handler.t) (dacc1 :
    Simplify_import.DA.t) (cbl : bool) (denv_b : Simplify_import.DE.t) (rh :
    decl.Replay_history.t) (n : nat) (v : ocaml_state) (dacc_b :
    Simplify_import.DA.t) (vb : ocaml_state) : Prop :=
  exists s1 v1 s2 v2 s3 v3 s4 v4 s5,
    run (decl.Replay_history.replay_continuation_mapping rh) n v = Returned
       RHx.Still_recording s1
    /\ run (Simplify_import.DA.with_denv dacc1 denv_b) n s1 = Returned v1 s2
    /\ run (if cbl then ret v1 else Simplify_import.DA.map_denv v1
       Simplify_import.DE.set_has_seen_a_non_liftable_continuation) n s2 =
       Returned v2 s3
    /\ run (Simplify_import.DA.continuation_uses_env v2) n s3 = Returned v3 s4
    /\ run (Simplify_import.CUE.record_continuation_arity v3 (rec_handlers ip
       chs)) n s4 = Returned v4 s5
    /\ run (Simplify_import.DA.with_continuation_uses_env v2 v4) n s5 =
       Returned dacc_b vb.

(* FROM THE BODY TO THE LOOP: twenty-three computations at the fuel
   [m] from the state [w0], on the accumulator [dacc_ab] that the
   callback of the body is given. [dacc_c]: that accumulator with its
   lifted constants taken out ([consts_b]); [cue_b]: its uses;
   [alc_prev]: what it says of lifting; [all_conts]: the
   continuations of the group; [used]: those that the body uses;
   [iepa]: the extra parameters of the invariant parameters;
   [common]: the environment common to the handlers; [dacc_h0]: the
   accumulator that the loop is given. [prepare_dacc_for_handlers] is
   run at the fuel [More g]. *)
Definition rec_handlers_station (ip : Bound_parameters.t) (chs :
    Continuation.Lmap.t decl.One_recursive_handler.t) (dj :
    Simplify_import.DE.t) (g : fuel) (dacc_ab : Simplify_import.DA.t) (m :
    nat) (w0 : ocaml_state) (dacc_c : Simplify_import.DA.t) (consts_b :
    decl.Lifted_constant_state.t) (cue_b : decl.Continuation_uses_env.t)
    (alc_prev : decl.Are_lifting_conts.t) (all_conts : Continuation.Set_.t)
    (used : Continuation.Set_.t) (iepa :
    decl.Continuation_extra_params_and_args.t) (common : decl.Downwards_env.t)
    (dacc_h0 : Simplify_import.DA.t) (w : ocaml_state) : Prop :=
  exists v1 s1 s2 s3 s4 v2 s5 v3 s6 v4 s7 v5 s8 s9 v6 s10 s11 v7 s12 v8 s13 v9
    s14 v10 s15 v11 s16 v12 s17 v13 v14 v15 s18 v16 s19 v17 s20 s21 s22 v18,
    run (Simplify_import.DA.are_lifting_conts dacc_ab) m w0 = Returned v1 s1
    /\ run (Simplify_import.DA.get_and_clear_lifted_constants dacc_ab) m s1 =
       Returned (dacc_c, consts_b) s2
    /\ run (Simplify_import.DA.continuation_uses_env dacc_c) m s2 = Returned
       cue_b s3
    /\ run (Simplify_import.DA.are_lifting_conts dacc_c) m s3 = Returned
       alc_prev s4
    /\ run (decl.Are_lifting_conts.no_lifting
       decl.Are_lifting_conts.In_recursive_continuation) m s4 = Returned v2 s5
    /\ run (Simplify_import.DA.with_are_lifting_conts dacc_c v2) m s5 =
       Returned v3 s6
    /\ run (Simplify_import.DE.set_at_unit_toplevel_state dj false) m s6 =
       Returned v4 s7
    /\ run (Continuation.Lmap.keys chs) m s7 = Returned v5 s8
    /\ run (Continuation.Set_.of_list v5) m s8 = Returned all_conts s9
    /\ run (Simplify_import.CUE.all_continuations_used cue_b) m s9 = Returned
       v6 s10
    /\ run (Continuation.Set_.inter all_conts v6) m s10 = Returned used s11
    /\ run (Continuation.Set_.elements all_conts) m s11 = Returned v7 s12
    /\ run (papp1 Simplify_import.CUE.get_continuation_uses cue_b) m s12 =
       Returned v8 s13
    /\ run (List.filter_map v8 v7) m s13 = Returned v9 s14
    /\ run (Bound_parameters.arity ip) m s14 = Returned v10 s15
    /\ run
       (decl.Continuation_uses.get_arg_types_by_use_id_for_invariant_params
       v10 v9) m s15 = Returned v11 s16
    /\ run (List.concat_map decl.Continuation_uses.get_uses v9) m s16 =
       Returned v12 s17
    /\ run (LCx.prepare_dacc_for_handlers (More g) v3 None v4 ip true consts_b
       Continuation.Sort.Normal_or_exn None v12 decl.Lifted_cont_params.empty
       v11) m s17 = Returned (T4 dacc_h0 v13 v14 v15) s18
    /\ run (LCx.arg_types_by_use_id_for_lifting decl.Lifted_cont_params.empty
       v12) m s18 = Returned v16 s19
    /\ run (Simplify_import.DE.machine_width v4) m s19 = Returned v17 s20
    /\ run (decl.Unbox_continuation_params.compute_extra_params_and_args v17
       v13 (v11 ++ v16) v15) m s20 = Returned iepa s21
    /\ run (Simplify_import.DA.denv dacc_h0) m s21 = Returned common s22
    /\ run (assert_ (negb v14)) m s22 = Returned v18 w.

(* THE LOOP TAKES A CONTINUATION: three computations at the fuel [p]
   from the state [x0]. [cont] is the least of [reach]; [reach1] is
   [reach] without it; its handler of the group has the parameters
   [hp], the term [hh] and the mark [hc]. *)
Definition rec_pick_station (chs : Continuation.Lmap.t
    decl.One_recursive_handler.t) (reach : Continuation.Set_.t) (p : nat) (x0
    : ocaml_state) (cont : Continuation.Set_.elt) (reach1 :
    Continuation.Set_.t) (hp : Bound_parameters.t) (hh : Flambda.Expr.t) (hc :
    bool) (x1 : ocaml_state) : Prop :=
  exists s1 s2,
    run (Continuation.Set_.min_elt_opt reach) p x0 = Returned (Some cont) s1
    /\ run (Continuation.Set_.remove cont reach) p s1 = Returned reach1 s2
    /\ run (Continuation.Lmap.find cont chs) p s2 = Returned {| ORHx.params :=
       hp; ORHx.handler := hh; ORHx.is_cold := hc |} x1.

(* TO THE HANDLER'S TERM: twenty-one computations from the state
   [x1]. The handler's environment is [common] with the parameters
   [hp] AT UNKNOWN TYPES, the lifted constants [c] and the code age
   relation of the accumulator; the unboxing decisions are made
   ([decisions]); the uses are reset and the flow analysis enters the
   continuation ([dacc_h]). *)
Definition rec_enter_station (common : decl.Downwards_env.t) (c :
    Simplify_import.LCS.t) (dacc : Simplify_import.DA.t) (ip :
    Bound_parameters.t) (cont : Continuation.Set_.elt) (hp :
    Bound_parameters.t) (hc : bool) (p : nat) (x1 : ocaml_state) (cold : bool)
    (decisions : Unbox_continuation_params.Decisions.t) (dacc_h :
    Simplify_import.DA.t) (x2 : ocaml_state) : Prop :=
  exists v1 s1 v2 s2 v3 s3 v4 s4 s5 v5 s6 v6 s7 v7 s8 v8 s9 v9 s10 v10 s11 v11
    s12 v12 s13 v13 s14 v14 s15 v15 s16 v16 s17 v17 s18 v18 s19 v19 s20,
    run (Simplify_import.DE.at_unit_toplevel common) p x1 = Returned v1 s1
    /\ run (assert_ (negb v1)) p s1 = Returned v2 s2
    /\ run (Simplify_import.DE.add_parameters_with_unknown_types false None
       None common hp) p s2 = Returned v3 s3
    /\ run (if hc then Simplify_import.DE.mark_as_cold v3 else ret v3) p s3 =
       Returned v4 s4
    /\ run (Simplify_import.DE.is_cold v4) p s4 = Returned cold s5
    /\ run (Simplify_import.DE.add_lifted_constant_state None v4 c) p s5 =
       Returned v5 s6
    /\ run (Simplify_import.DA.typing_env dacc) p s6 = Returned v6 s7
    /\ run (Simplify_import.TE.code_age_relation v6) p s7 = Returned v7 s8
    /\ run (Simplify_import.DE.with_code_age_relation v7 v5) p s8 = Returned
       v8 s9
    /\ run (Simplify_import.DE.typing_env v8) p s9 = Returned v9 s10
    /\ run (Simplify_import.TE.find_params v9 hp) p s10 = Returned v10 s11
    /\ run (decl.Unbox_continuation_params.make_decisions
       decl.Unbox_continuation_params.Recursive v8 hp v10) p s11 = Returned
       (v11, decisions) s12
    /\ run (Simplify_import.DA.with_denv dacc v11) p s12 = Returned v12 s13
    /\ run (Simplify_import.DA.typing_env v12) p s13 = Returned v13 s14
    /\ run (Simplify_import.TE.notify_test_observer v13 cont) p s14 = Returned
       v14 s15
    /\ run (Simplify_import.DA.continuation_uses_env v12) p s15 = Returned v15
       s16
    /\ run (Simplify_import.CUE.reset_uses v15) p s16 = Returned v16 s17
    /\ run (Simplify_import.DA.with_continuation_uses_env v12 v16) p s17 =
       Returned v17 s18
    /\ run (Bound_parameters.append ip hp) p s18 = Returned v18 s19
    /\ run (papp4 Flow.Acc.enter_continuation cont true false v18) p s19 =
       Returned v19 s20
    /\ run (Simplify_import.DA.map_flow_acc v17 v19) p s20 = Returned dacc_h
       x2.

(* FROM THE HANDLER'S TERM: seven computations at the fuel [q] from
   the state [y0], on the accumulator [dacc_ah] that the callback of
   the handler is given. The flow analysis leaves the continuation
   ([dacc_x]); the uses in the handler are marked not inlinable and
   joined to the uses so far ([cue1]); [used1]: the continuations of
   the group that the handler uses. *)
Definition rec_exit_station (cont : Continuation.Set_.elt) (cue :
    Simplify_import.CUE.t) (all_conts : Continuation.Set_.t) (dacc_ah :
    decl.Downwards_acc.t) (q : nat) (y0 : ocaml_state) (dacc_x :
    Simplify_import.DA.t) (cue1 : Simplify_import.CUE.t) (used1 :
    Continuation.Set_.t) (y1 : ocaml_state) : Prop :=
  exists v1 s1 s2 v2 s3 v3 s4 s5 v4 s6,
    run (papp1 Flow.Acc.exit_continuation cont) q y0 = Returned v1 s1
    /\ run (Simplify_import.DA.map_flow_acc dacc_ah v1) q s1 = Returned dacc_x
       s2
    /\ run (Simplify_import.DA.continuation_uses_env dacc_x) q s2 = Returned
       v2 s3
    /\ run (Simplify_import.CUE.mark_non_inlinable v2) q s3 = Returned v3 s4
    /\ run (Simplify_import.CUE.union cue v3) q s4 = Returned cue1 s5
    /\ run (Simplify_import.CUE.all_continuations_used v3) q s5 = Returned v4
       s6
    /\ run (Continuation.Set_.inter all_conts v4) q s6 = Returned used1 y1.

(* TO THE NEXT TURN: six computations from the state [y1]. The lifted
   constants are taken out ([dacc_l1], joined to [c]: [c1]); [cont]
   is added to those simplified ([done1]); the continuations that the
   handler uses and that are not simplified are added to those to
   simplify ([reach2]); the handler simplified is added to the
   handlers ([hs1]). *)
Definition rec_next_station (c : Simplify_import.LCS.t) (done :
    Continuation.Set_.t) (hs : Continuation.Map.t
    LCx.handler_after_downwards_traversal) (cont : Continuation.Set_.elt)
    (reach1 : Continuation.Set_.t) (hp : Bound_parameters.t) (hh :
    Flambda.Expr.t) (hc : bool) (cold : bool) (decisions :
    Unbox_continuation_params.Decisions.t) (se_h : decl.Simplified_expr.t)
    (used1 : Continuation.Set_.t) (dacc_x : Simplify_import.DA.t) (q : nat)
    (y1 : ocaml_state) (c1 : Simplify_import.LCS.t) (reach2 :
    Continuation.Set_.t) (done1 : Continuation.Set_.t) (hs1 :
    Continuation.Map.t LCx.handler_after_downwards_traversal) (dacc_l1 :
    Simplify_import.DA.t) (y : ocaml_state) : Prop :=
  exists v1 s1 s2 s3 v2 s4 s5,
    run (Simplify_import.DA.get_and_clear_lifted_constants dacc_x) q y1 =
       Returned (dacc_l1, v1) s1
    /\ run (Simplify_import.LCS.union c v1) q s1 = Returned c1 s2
    /\ run (Continuation.Set_.add cont done) q s2 = Returned done1 s3
    /\ run (Continuation.Set_.diff used1 done1) q s3 = Returned v2 s4
    /\ run (Continuation.Set_.union reach1 v2) q s4 = Returned reach2 s5
    /\ run (Continuation.Map.add cont (rec_rebuild hp hh hc se_h cold used1
       decisions) hs) q s5 = Returned hs1 y.

(* THE LOOP HAS NO CONTINUATION LEFT: three computations at the fuel
   [p] from the state [x0]. [KSx.min_elt_opt] answers none; the
   accumulator is given back what it said of lifting, and its lifted
   continuations are taken out: there is none ([dacc_e0]). *)
Definition rec_end_prefix_station (alc_prev : decl.Are_lifting_conts.t) (reach
    : Continuation.Set_.t) (dacc_l : Simplify_import.DA.t) (p : nat) (x0 :
    ocaml_state) (dacc_e0 : Simplify_import.DA.t) (x1 : ocaml_state) : Prop :=
  exists s1 v1 s2,
    run (Continuation.Set_.min_elt_opt reach) p x0 = Returned None s1
    /\ run (Simplify_import.DA.with_are_lifting_conts dacc_l alc_prev) p s1 =
       Returned v1 s2
    /\ run (Simplify_import.DA.get_and_clear_lifted_continuations v1) p s2 =
       Returned (dacc_e0, []) x1.

(* TO THE END, from the state [x2]: nine computations. The lifted
   constants are put back; the uses of the continuations of the group
   are taken out of the uses; each handler simplified is made a
   handler to rebuild; the handlers are sorted; the simplified
   expression of the [Let_cont] is made ([se_e]) of the simplified
   body [se_b]. *)
Definition rec_end_station (dj : Simplify_import.DE.t) (plc :
    decl.Lifted_constant_state.t) (ip : Bound_parameters.t) (chs :
    Continuation.Lmap.t decl.One_recursive_handler.t) (cue_b :
    decl.Continuation_uses_env.t) (dacc_c : Simplify_import.DA.t) (se_b :
    Simplify_import.SE.t) (consts_b : decl.Lifted_constant_state.t) (iepa :
    decl.Continuation_extra_params_and_args.t) (c : Simplify_import.LCS.t)
    (cue : Simplify_import.CUE.t) (hs : Continuation.Map.t
    LCx.handler_after_downwards_traversal) (dacc_e0 : Simplify_import.DA.t) (p
    : nat) (x2 : ocaml_state) (dacc_e : Simplify_import.DA.t) (se_e :
    Simplify_import.SE.t) (x : ocaml_state) : Prop :=
  exists v1 s1 v2 s2 v3 s3 v4 s4 v5 s5 s6 v6 s7 v7 s8,
    run (Simplify_import.DA.add_to_lifted_constant_accumulator None dacc_e0 c)
       p x2 = Returned v1 s1
    /\ run (Simplify_import.DA.add_to_lifted_constant_accumulator None v1 plc)
       p s1 = Returned v2 s2
    /\ run (Continuation.Map.fold (fun (cont : Continuation.Map.key) (_ :
       LCx.handler_after_downwards_traversal) (cont_uses_env :
       Simplify_import.CUE.t) => Simplify_import.CUE.remove cont_uses_env
       cont) hs cue) p s2 = Returned v3 s3
    /\ run (Simplify_import.DA.with_continuation_uses_env v2 v3) p s3 =
       Returned v4 s4
    /\ run (Continuation.Map.mapi (LCx.create_handler_to_rebuild (rec_data dj
       plc ip chs cue_b dacc_c se_b cue consts_b c iepa hs)) hs) p s4 =
       Returned v5 s5
    /\ run (Simplify_import.DA.map_flow_acc v4 (fun flow_acc : Flow.Acc.t =>
       Continuation.Map.fold (fun (cont : Continuation.Map.key) (handler :
       decl.Simplified_expr.simplified_handler_) (flow_acc0 : Flow.Acc.t) =>
       decl.Simplified_expr.match_simplified_handler_ handler (fun (_ :
       Bound_parameters.t) (_ : decl.Simplified_expr.t) (_ _ : bool)
       (extra_params_and_args invariant_extra_params_and_args :
       decl.Continuation_extra_params_and_args.t) (_ :
       Apply_cont_rewrite_id.Set_.t) => let! tmp1 :=
       Simplify_import.EPA.concat extra_params_and_args
       invariant_extra_params_and_args in Flow.Acc.add_extra_params_and_args
       cont tmp1 flow_acc0)) v5 flow_acc)) p s5 = Returned dacc_e s6
    /\ run (LCx.sort_handlers (rec_data dj plc ip chs cue_b dacc_c se_b cue
       consts_b c iepa hs) v5) p s6 = Returned v6 s7
    /\ run (Simplify_import.EPA.extra_params iepa) p s7 = Returned v7 s8
    /\ run (Simplify_import.SE.simplified_let_cont
       (decl.Simplified_expr.mk_simplified_let_cont_handlers false v6 ip v7)
       se_b) p s8 = Returned se_e x.

(* ======================================================================== *)
(* 3. The conditions that select a branch                                   *)
(* ======================================================================== *)

(* At the actual call (the computations of [rec_prefix_station] before
   it), where [Replay_history.replay_continuation_mapping] returns, it
   answers [Still_recording]. *)
Definition still_recording_at (dacc : DAt)
    (handlers : SimplifyPort.decl.Flambda.Recursive_let_cont_handlers.t)
    (n : nat) (s : ocaml_state) : Prop :=
  forall (ip : BPs) (body : FlE) (chs : ORHs) (dacc1 : DAt) (plc : LCSt)
    (cbl : bool) (dj denv_b : DEt) (rh : RHx.t) (v : ocaml_state),
    rec_prefix_station dacc handlers n s ip body chs dacc1 plc cbl dj denv_b
      rh v ->
    forall (r : RHx.replay_result (KMx.t Kc)) (v' : ocaml_state),
      run (RHx.replay_continuation_mapping rh) n v = Returned r v' ->
      r = RHx.Still_recording.

(* Where [DA.are_lifting_conts] returns on the accumulator that the
   callback of the body is given, it does not answer
   [Lifting_out_of]. *)
Definition not_lifting_out_at (dacc_ab : DAt) (m : nat) (w0 : ocaml_state)
    : Prop :=
  forall (alc : ALCx.t) (w : ocaml_state) (k : Kc),
    run (DAx.are_lifting_conts dacc_ab) m w0 = Returned alc w ->
    alc <> ALCx.Lifting_out_of k.

(* At a call of the loop with no continuation left: where
   [DA.get_and_clear_lifted_continuations] returns, it answers no
   lifted continuation. *)
Definition no_lifted_continuation_at (alc_prev : ALCx.t) (reach : KSx.t)
    (dacc_l : DAt) (p : nat) (x0 : ocaml_state) : Prop :=
  forall (s1 : ocaml_state) (d1 : DAt) (s2 : ocaml_state) (d2 : DAt)
    (l : list (DEt * OHx.t)) (x1 : ocaml_state),
    run (KSx.min_elt_opt reach) p x0 = Returned None s1 ->
    run (DAx.with_are_lifting_conts dacc_l alc_prev) p s1 = Returned d1 s2 ->
    run (DAx.get_and_clear_lifted_continuations d1) p s2
    = Returned (d2, l) x1 ->
    l = [].

(* THE GROUP IS NOT SPECIALIZED: [Continuation.Map.get_singleton] of
   the handlers simplified answers none; or it answers one, and the
   test of the text, whether its continuation is among those to
   specialize, answers false. From the state [x1] to the state
   [x2]. *)
Definition not_specialized (hs : KMx.t HADT) (dacc_e0 : DAt) (p : nat)
    (x1 x2 : ocaml_state) : Prop :=
  run (KMx.get_singleton hs) p x1 = Returned None x2
  \/ exists (sc : Kc) (sh : HADT) (s1 : ocaml_state) (st : KSx.t)
       (s2 : ocaml_state),
       run (KMx.get_singleton hs) p x1 = Returned (Some (sc, sh)) s1
       /\ run (DAx.continuations_to_specialize dacc_e0) p s1 = Returned st s2
       /\ run (KSx.mem sc st) p s2 = Returned false x2.

(* At a call of the loop with no continuation left (the computations
   of [rec_end_prefix_station] before it): where the group has one
   handler simplified and the test of the text returns, it answers
   false. *)
Definition no_specialization_at (alc_prev : ALCx.t) (reach : KSx.t)
    (hs : KMx.t HADT) (dacc_l : DAt) (p : nat) (x0 : ocaml_state) : Prop :=
  forall (dacc_e0 : DAt) (x1 : ocaml_state) (sc : Kc) (sh : HADT)
    (s1 : ocaml_state) (st : KSx.t) (s2 : ocaml_state) (b : bool)
    (x2 : ocaml_state),
    rec_end_prefix_station alc_prev reach dacc_l p x0 dacc_e0 x1 ->
    run (KMx.get_singleton hs) p x1 = Returned (Some (sc, sh)) s1 ->
    run (DAx.continuations_to_specialize dacc_e0) p s1 = Returned st s2 ->
    run (KSx.mem sc st) p s2 = Returned b x2 ->
    b = false.

(* ======================================================================== *)
(* 4. The statements                                                        *)
(* ======================================================================== *)

(* THE CALLS OF [simplify_single_recursive_handler], at any fuel [gk]
   of it, any continuation [K] given and the simplifier at a fuel. *)
Definition simplify_single_recursive_handler_calls_statement : Prop :=
  forall (gk f1 : fuel) (cue : CUEt) (ip : BPs) (c : LCSt)
    (all_conts : KSx.t) (common : DEt) (dacc : DAt) (cont : Kc) (hp : BPs)
    (hh : FlE) (hc : bool) (K : DAt -> HADT -> CUEt -> M (SEt * DAt))
    (p : nat) (x1 : ocaml_state) (r2 : SEt * DAt) (t2 : ocaml_state),
    run
      (LCx.simplify_single_recursive_handler gk
         (SimplifyPort.Simplify_expr.simplify_expr f1) cue ip c all_conts
         common dacc cont
         {| ORHx.params := hp; ORHx.handler := hh; ORHx.is_cold := hc |} K)
      p x1
    = Returned r2 t2 ->
    exists (cold : bool) (decisions : UDt) (dacc_h : DAt) (x2 : ocaml_state)
      (cbh : dtu_type),
      rec_enter_station common c dacc ip cont hp hc p x1 cold decisions
        dacc_h x2
      /\ run (SimplifyPort.Simplify_expr.simplify_expr f1 dacc_h hh cbh) p x2
         = Returned r2 t2
      /\ forall (dacc_ah : DAt) (se_h : SEt) (q : nat) (y0 : ocaml_state)
           (r3 : SEt * DAt) (t3 : ocaml_state),
           run (cbh dacc_ah se_h) q y0 = Returned r3 t3 ->
           exists (dacc_x : DAt) (cue1 : CUEt) (used1 : KSx.t)
             (y1 : ocaml_state),
             rec_exit_station cont cue all_conts dacc_ah q y0 dacc_x cue1
               used1 y1
             /\ run
                  (K dacc_x (rec_rebuild hp hh hc se_h cold used1 decisions)
                     cue1)
                  q y1
                = Returned r3 t3.

(* THE CALLS OF THE WAY DOWN OF A RECURSIVE [Let_cont], IN ONE
   STATEMENT. *)
Definition simplify_let_cont_recursive_calls_statement : Prop :=
  forall (f1 : fuel) (dacc : DAt)
    (handlers : SimplifyPort.decl.Flambda.Recursive_let_cont_handlers.t)
    (dtu : dtu_type) (n : nat) (s : ocaml_state) (out : SEt * DAt)
    (s' : ocaml_state),
    create_recursive_answers_constructor ->
    still_recording_at dacc handlers n s ->
    run
      (LCx.simplify_let_cont (SimplifyPort.Simplify_expr.simplify_expr f1)
         dacc (SimplifyPort.decl.Flambda.Recursive handlers) dtu)
      n s
    = Returned out s' ->
    exists (ip : BPs) (body : FlE) (chs : ORHs) (dacc1 : DAt) (plc : LCSt)
      (cbl : bool) (dj denv_b : DEt) (rh : RHx.t) (v : ocaml_state)
      (dacc_b : DAt) (vb : ocaml_state) (cb1 : dtu_type),
      rec_prefix_station dacc handlers n s ip body chs dacc1 plc cbl dj
        denv_b rh v
      /\ rec_body_station ip chs dacc1 cbl denv_b rh n v dacc_b vb
      /\ run (SimplifyPort.Simplify_expr.simplify_expr f1 dacc_b body cb1) n
           vb
         = Returned out s'
      /\ forall (dacc_ab : DAt) (se_b : SEt) (m : nat) (w0 : ocaml_state)
           (r1 : SEt * DAt) (t1 : ocaml_state),
           not_lifting_out_at dacc_ab m w0 ->
           run (cb1 dacc_ab se_b) m w0 = Returned r1 t1 ->
           exists (g : fuel) (dacc_c : DAt) (consts_b : LCSt) (cue_b : CUEt)
             (alc_prev : ALCx.t) (all_conts used : KSx.t) (iepa : EPAt)
             (common : DEt) (dacc_h0 : DAt) (w : ocaml_state)
             (LOOP : loop_type),
             rec_handlers_station ip chs dj g dacc_ab m w0 dacc_c consts_b
               cue_b alc_prev all_conts used iepa common dacc_h0 w
             /\ run
                  (LOOP g consts_b cue_b used KSx.empty KMx.empty dacc_h0)
                  m w
                = Returned r1 t1
             /\ forall (fl : fuel) (c : LCSt) (cue : CUEt)
                  (reach done : KSx.t) (hs : KMx.t HADT) (dacc_l : DAt)
                  (p : nat) (x0 : ocaml_state) (r2 : SEt * DAt)
                  (t2 : ocaml_state),
                  no_lifted_continuation_at alc_prev reach dacc_l p x0 ->
                  no_specialization_at alc_prev reach hs dacc_l p x0 ->
                  run (LOOP fl c cue reach done hs dacc_l) p x0
                  = Returned r2 t2 ->
                  exists g' : fuel,
                    fl = More g'
                    /\ ((exists (cont : Kc) (reach1 : KSx.t) (hp : BPs)
                           (hh : FlE) (hc : bool) (x1 : ocaml_state)
                           (cold : bool) (decisions : UDt) (dacc_h : DAt)
                           (x2 : ocaml_state) (cbh : dtu_type),
                           rec_pick_station chs reach p x0 cont reach1 hp hh
                             hc x1
                           /\ rec_enter_station common c dacc_l ip cont hp hc
                                p x1 cold decisions dacc_h x2
                           /\ run
                                (SimplifyPort.Simplify_expr.simplify_expr f1
                                   dacc_h hh cbh)
                                p x2
                              = Returned r2 t2
                           /\ forall (dacc_ah : DAt) (se_h : SEt) (q : nat)
                                (y0 : ocaml_state) (r3 : SEt * DAt)
                                (t3 : ocaml_state),
                                run (cbh dacc_ah se_h) q y0
                                = Returned r3 t3 ->
                                exists (dacc_x : DAt) (cue1 : CUEt)
                                  (used1 : KSx.t) (y1 : ocaml_state)
                                  (c1 : LCSt) (reach2 done1 : KSx.t)
                                  (hs1 : KMx.t HADT) (dacc_l1 : DAt)
                                  (y : ocaml_state),
                                  rec_exit_station cont cue all_conts
                                    dacc_ah q y0 dacc_x cue1 used1 y1
                                  /\ rec_next_station c done hs cont reach1
                                       hp hh hc cold decisions se_h used1
                                       dacc_x q y1 c1 reach2 done1 hs1
                                       dacc_l1 y
                                  /\ run
                                       (LOOP g' c1 cue1 reach2 done1 hs1
                                          dacc_l1)
                                       q y
                                     = Returned r3 t3)
                        \/ exists (dacc_e0 : DAt) (x1 x2 : ocaml_state)
                             (dacc_e : DAt) (se_e : SEt) (x : ocaml_state),
                             rec_end_prefix_station alc_prev reach dacc_l p
                               x0 dacc_e0 x1
                             /\ not_specialized hs dacc_e0 p x1 x2
                             /\ rec_end_station dj plc ip chs cue_b dacc_c
                                  se_b consts_b iepa c cue hs dacc_e0 p x2
                                  dacc_e se_e x
                             /\ run (dtu dacc_e se_e) p x = Returned r2 t2).
