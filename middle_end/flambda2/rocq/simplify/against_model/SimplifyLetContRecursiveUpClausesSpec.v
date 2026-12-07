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

(* CR mshinwell: the definitions [rec_up_k_asks], [rec_up_turn_asks],
   [rec_up_loop_asks] and [let_cont_rec_asks_up_clause] name the
   stations of SimplifyLetContRecursiveRebuildCallsSpec.v IN THE ORDER
   OF THE PATH of the way up of one recursive group in
   Simplify_let_cont_expr.v ([prepare_to_rebuild_handlers], which begins
   at line 1310 of that text, [rebuild_continuation_handlers_loop] with
   the local loop of its arm of a recursive group, 1196,
   [rebuild_single_recursive_handler], 1129, [prepare_to_rebuild_body],
   810, and [rebuild_let_cont_], 642), with a recursion on the fuel of
   that loop, and say what is asked at each station. They write out no
   call of that text: the calls are in the stations, and the file of the
   stations has its own CR. ONE DEFINITION ([rec_up_end_asks]) names
   two functions of the text of the accumulator
   ([Upwards_acc.creation_dacc], [Upwards_acc.flow_result]), each in
   an equation. Simplify_let_cont_expr.v follows
   middle_end/flambda2/simplify/simplify_let_cont_expr.ml (Git blob
   1e6776fc47b1065bac6f7441cda8d138509731a2; there the five functions
   begin at lines 922, 836, 788, 524 and 383), a file under the
   compiler's licence (LGPL-2.1 with the special exception on linking,
   the file LICENSE at the root of this repository). The head above is
   the MIT head of this folder. Which notice should this file carry: the
   donor's head, this one, or both with separately scoped notices? *)

(* This file gives the clause of [asks_up] at a recursive [Let_cont] in the
   choice of the induction over a term (SimplifyExprInductionSpec.v), and
   the data of such a [Let_cont] ([let_cont_rec_data_of]): a reading of the
   simplified expression is a [Let_cont] of one recursive group around the
   rest, and the simplified expression of the rest has the data of the body.
   SimplifyLetContRecursiveUpSpec.v states the case of the induction at these
   clauses. README.md explains the terms used here.

   The clause ([let_cont_rec_asks_up_clause]) is a nest over the stations of
   SimplifyLetContRecursiveRebuildCallsSpec.v, in the order of the path of
   the way up of one recursive group in Simplify_let_cont_expr.v. A station
   says that the computations of one stretch of the text return; the nest
   says what holds of whatever values they return, not that they return. It
   recurs on the fuel of the loop of [rebuild_continuation_handlers_loop];
   each turn of the loop rebuilds one handler, and the body is rebuilt after
   the loop. Both are rebuilt under the answers of the [Let_cont] (the
   endings allowed for the rebuilt term at each exit of the term), except at
   the exits by the continuations of the group ([rec_answers_inside]). At the
   end a reading of the expression made must be a recursive [Let_cont]
   around the rebuilt body ([rec_up_end_asks]).

   The one statement, [let_cont_rec_asks_up_monotone_statement], is proved
   in SimplifyLetContRecursiveUpClausesProofs.v: if [A] implies [A'] at
   every input, the clause at [A] implies the clause at [A']. *)

From Stdlib Require Import ZArith List.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaContainerTypesSpec FlambdaValueSpec FlambdaSemanticsSpec FlambdaBindersSpec.
From OxCamlFlambda2Types Require Import FlambdaTypingEnv.
From Simplify Require Import Port_monad Kit_laws.
Require Simplify.Simplify_expr Simplify.env.Upwards_acc.
From Simplify.decl Require Apply_cont_rewrite_id Bound_parameters
  Continuation Continuation_extra_params_and_args Cost_metrics
  Name_occurrences Rebuilt_expr Simplified_expr Upwards_acc Upwards_env.
From SimplifyAgainstModel Require Import FlambdaModelExitsSpec.
From SimplifyAgainstModel Require Import SimplifyExprInductionSpec
  SimplifyLetContRebuildCallsSpec SimplifyLetContUpClausesSpec
  SimplifyLetContRecursiveRebuildCallsSpec.
(* The modules that name the states are imported last. *)
From SimplifyAgainstModel Require Import SimplifyStatesSpec
  SimplifyCodesDecl SimplifyReachedSpec SimplifyTextCallsSpec.
Import ListNotations.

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
Local Abbreviation HMAP := (KMu.t SEu.simplified_handler_).
Local Abbreviation RBS := (KLu.t LCu.rebuilt_handler).
Local Abbreviation group_type :=
  (list (continuation * continuation_handler)).
Local Abbreviation asks_up_type :=
  (ocaml_state -> UAt -> Typing_env.t -> SEt -> FlambdaTermLanguage.expr -> Prop).

(* ======================================================================== *)
(* 1. The data of a recursive [Let_cont]                                    *)
(* ======================================================================== *)

(* The data of a recursive [Let_cont] under the readings [X] of a state,
   given the data [D_b] of the body. [D_hs], the data of the handlers' terms,
   is not used: the handlers are in a map of the compiler. *)
Definition let_cont_rec_data_of (X : expr_readings)
    (D_hs : continuation -> inner_data) (D_b : inner_data)
    (tenv : Typing_env.t) (handlers : group_type) (body : FlambdaTermLanguage.expr)
    (se : SEt) : Prop :=
  exists (rest : SEu.simplified_lets_and_let_conts_)
    (t : SEu.simplified_terminator_)
    (r : Simplify.decl.Removed_operations.t) (c at_unit_toplevel : bool)
    (hsmap : HMAP) (original_invariant_params invariant_extra_params : BPs)
    (se_b : SEt),
    (* CR-someday mshinwell: The data leave out a simplified expression of
       another shape, such as a [Let_cont] of several groups or of a group
       that is not recursive. *)
    se_parts X se
    = (SEu.Simplified_let_cont
         (one_recursive_group at_unit_toplevel hsmap
            original_invariant_params invariant_extra_params)
         rest,
       t, r, c)
    /\ se_parts X se_b = (rest, t, r, c)
    /\ D_b tenv se_b.

(* ======================================================================== *)
(* 2. The turns                                                             *)
(* ======================================================================== *)

(* One turn of the loop: the continuation taken and its reading, its
   handler's parameters, metadata and term, the environment under which it is
   rebuilt, and the states, accumulators and expressions of its rebuilding. *)
Record rec_up_turn : Type := {
  ut_cont : Kc;
  ut_k : continuation;
  ut_params : list variable;
  ut_metadata : handler_metadata;
  ut_term : FlambdaTermLanguage.expr;
  ut_target : Typing_env.t;
  ut_sh : SEt;
  ut_x2 : ocaml_state;
  ut_uacc2 : UAt;
  ut_y0 : ocaml_state;
  ut_re_h : REt;
  ut_uacc_h : UAt
}.

(* What the rebuilding of the handler of a turn hands on: [up_post]
   (SimplifyExprInductionSpec.v) of the handler's term under the environment
   of the turn and the answers inside. *)
Definition rec_up_turn_post (St : states) (Xs : ocaml_state -> expr_readings)
    (Us : ocaml_state -> up_readings) (good : good_type)
    (acc_ok : ocaml_state -> UAt -> Prop) (after_in : answers)
    (t : rec_up_turn) : Prop :=
  up_post St Xs Us good acc_ok
    (inside_world (ut_target t) after_in (ut_term t)) (ut_x2 t) (ut_sh t)
    (ut_uacc2 t) (ut_y0 t) (ut_re_h t) (ut_uacc_h t).

(* The first turn of a continuation of the model, if there is one. *)
Fixpoint up_turn_of (k : continuation) (hist : list rec_up_turn)
    : option rec_up_turn :=
  match hist with
  | [] => None
  | t :: l => if Pos.eqb (ut_k t) k then Some t else up_turn_of k l
  end.

(* The environments after the turns: a continuation that has a turn has
   the environment of that turn; any other has none. *)
Definition up_target_after (hist : list rec_up_turn) (k : continuation)
    : option Typing_env.t :=
  match up_turn_of k hist with
  | Some t => Some (ut_target t)
  | None => None
  end.

(* ======================================================================== *)
(* 3. The nest of the clause of [asks_up]                                   *)
(* ======================================================================== *)

(* The answers under which the handlers and the body are rebuilt: those of
   the [Let_cont], except at the exits by the continuations of the group,
   where the rebuilt term leaves as the term does. *)
Definition rec_answers_inside (handlers_m : group_type) (after : answers)
    : answers :=
  answers_same_among (map fst handlers_m) after.

(* What is asked at the end, at the state [x] where the calls of the end
   return [re_e] and [uacc_e], after the rebuilding of the body hands on
   [re_b] and [uacc_e0] at [x0], with the turns [hist]. *)
Definition rec_up_end_asks (St : states) (Xs : ocaml_state -> expr_readings)
    (Us : ocaml_state -> up_readings) (good : good_type)
    (acc_ok : ocaml_state -> UAt -> Prop) (s : ocaml_state) (uacc : UAt)
    (tenv : Typing_env.t) (names : list variable) (handlers_m : group_type)
    (body_m : FlambdaTermLanguage.expr) (after_in : answers)
    (hist : list rec_up_turn) (x0 : ocaml_state) (re_b : REt)
    (uacc_e0 : UAt) (x : ocaml_state) (re_e : REt) (uacc_e : UAt) : Prop :=
  ok St x
  /\ stays St x0 x
  /\ held St x (re_e, uacc_e)
  /\ ue_of (Xs x) uacc_e = ue_of (Xs s) uacc
  /\ Simplify.env.Upwards_acc.creation_dacc (ua_text (Xs x) uacc_e)
     = Simplify.env.Upwards_acc.creation_dacc (ua_text (Xs s) uacc)
  /\ Simplify.env.Upwards_acc.flow_result (ua_text (Xs x) uacc_e)
     = Simplify.env.Upwards_acc.flow_result (ua_text (Xs s) uacc)
  /\ acc_ok x uacc_e
  /\ forall body' : FlambdaTermLanguage.expr,
       rebuilt_reads (Xs x0) re_b body' ->
       rebuilt_under good tenv after_in body_m body' ->
       uacc_names (Xs x0) (Us x0) uacc_e0
         ([] ++ free_variables_of_expr body') ->
       Forall (rec_up_turn_post St Xs Us good acc_ok after_in) hist ->
       exists handlers' : group_type,
         rebuilt_reads (Xs x) re_e (Let_cont_recursive handlers' body')
         /\ uacc_names (Xs x) (Us x) uacc_e
              (names
               ++ free_variables_of_expr
                    (Let_cont_recursive handlers' body'))
         /\ code_closed (Let_cont_recursive handlers' body') = true
         /\ (handlers_bind_statics handlers_m = false ->
             handlers_bind_statics handlers' = false)
         /\ (forall k : continuation,
               FlambdaContainerTypesSpec.lookup k handlers_m = None ->
               FlambdaContainerTypesSpec.lookup k handlers' = None)
         (* CR-someday mshinwell: The clause leaves out a run with an exit of
            the body, or of a handler that has a turn, that meets the
            premises of [exits_admit_outside] and goes to a handler with no
            turn or cannot start it under the environment of its turn
            ([entries_admit]). *)
         /\ entries_admit good tenv (up_target_after hist) handlers_m body_m
         (* CR-someday mshinwell: The clause leaves out a run in which, for a
            handler that the loop took, the group made has no handler of the
            same continuation, parameters and metadata that rebuilds its term
            ([handlers_rebuilt]). *)
         /\ handlers_rebuilt good (up_target_after hist) after_in handlers_m
              handlers'.

(* What is asked where the loop has no handler left, at the state [x2] where
   its continuation is called, after a call of the loop at the state [xl] with
   the turns [hist]. *)
Definition rec_up_k_asks (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings)
    (Ss : ocaml_state -> switch_readings) (Wks : ocaml_state -> in_work)
    (Us : ocaml_state -> up_readings) (good : good_type)
    (covered : FlambdaTermLanguage.expr -> Prop) (answers_of : answers_of_type)
    (answers_ok : FlambdaTermLanguage.expr -> answers -> Prop)
    (acc_ok : ocaml_state -> UAt -> Prop) (A : asks_up_type)
    (s : ocaml_state) (uacc : UAt) (tenv : Typing_env.t)
    (names : list variable) (handlers_m : group_type)
    (body_m : FlambdaTermLanguage.expr) (after_in : answers) (n : nat) (no1 : NOt)
    (cm1 : CMt) (ue1 : UEt) (se_b : SEt) (hist : list rec_up_turn)
    (xl : ocaml_state) (ip : BPs) (rebuilt : RBS) (uacc_k : UAt)
    (x2 : ocaml_state) : Prop :=
  forall (uacc_b : UAt) (w : ocaml_state),
    rec_up_body_station uacc_k n x2 uacc_b w ->
    ok St w
    /\ stays St xl w
    /\ held St w (se_b, uacc_b)
    /\ covered body_m
    /\ term_data (Rs w) (Xs w) (Ss w) (Wks w) good body_m tenv se_b
    /\ A w uacc_b tenv se_b body_m
    /\ acc_ok w uacc_b
    /\ answers_of w uacc_b tenv after_in
    /\ answers_ok body_m after_in
    /\ uacc_names (Xs w) (Us w) uacc_b []
    /\ forall (x0 : ocaml_state) (re_b : REt) (uacc_e0 : UAt),
         ok St x0 ->
         stays St w x0 ->
         up_post St Xs Us good acc_ok (inside_world tenv after_in body_m) w
           se_b uacc_b x0 re_b uacc_e0 ->
         forall (re_e : REt) (uacc_e : UAt) (x : ocaml_state),
           rec_up_end_station ip rebuilt no1 cm1 ue1 re_b uacc_e0 n x0 re_e
             uacc_e x ->
           rec_up_end_asks St Xs Us good acc_ok s uacc tenv names handlers_m
             body_m after_in hist x0 re_b uacc_e0 x re_e uacc_e.

(* What is asked where the loop takes a handler, at a call of the loop at
   the state [xl] with the turns [hist]; [next] is what the next call of the
   loop asks. *)
Definition rec_up_turn_asks (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings)
    (Ss : ocaml_state -> switch_readings) (Wks : ocaml_state -> in_work)
    (Us : ocaml_state -> up_readings) (good : good_type)
    (covered : FlambdaTermLanguage.expr -> Prop) (answers_of : answers_of_type)
    (answers_ok : FlambdaTermLanguage.expr -> answers -> Prop)
    (acc_ok : ocaml_state -> UAt -> Prop) (A : asks_up_type)
    (handlers_m : group_type) (after_in : answers) (n : nat)
    (hist : list rec_up_turn) (uacc_l : UAt) (inv : option BPs)
    (remaining : HMAP) (rebuilt : RBS) (xl : ocaml_state)
    (next :
      list rec_up_turn -> UAt -> option BPs -> HMAP -> RBS -> ocaml_state ->
      Prop)
    : Prop :=
  forall (cont : Kc) (params : BPs) (sh : SEt) (ie ic : bool)
    (epa iepa : EPAt) (rids : RIDs) (remaining1 : HMAP) (x1 : ocaml_state)
    (uacc2 : UAt) (x2 : ocaml_state),
    rec_up_pick_station remaining n xl cont params sh ie ic epa iepa rids
      remaining1 x1 ->
    rec_up_enter_station uacc_l n x1 uacc2 x2 ->
    exists (params_m : list variable) (metadata : handler_metadata)
      (h_m : FlambdaTermLanguage.expr) (target : Typing_env.t),
      FlambdaContainerTypesSpec.lookup (cont_of (Xs x2) cont) handlers_m
      = Some (Handler params_m metadata h_m)
      /\ ok St x2
      /\ stays St xl x2
      /\ held St x2 (sh, uacc2)
      /\ covered h_m
      /\ term_data (Rs x2) (Xs x2) (Ss x2) (Wks x2) good h_m target sh
      /\ A x2 uacc2 target sh h_m
      /\ acc_ok x2 uacc2
      /\ answers_of x2 uacc2 target after_in
      /\ answers_ok h_m after_in
      /\ uacc_names (Xs x2) (Us x2) uacc2 []
      /\ forall (y0 : ocaml_state) (re_h : REt) (uacc_h : UAt),
           let t :=
             {| ut_cont := cont; ut_k := cont_of (Xs x2) cont;
                ut_params := params_m; ut_metadata := metadata;
                ut_term := h_m; ut_target := target; ut_sh := sh;
                ut_x2 := x2; ut_uacc2 := uacc2; ut_y0 := y0;
                ut_re_h := re_h; ut_uacc_h := uacc_h |}
           in
           ok St y0 ->
           stays St x2 y0 ->
           rec_up_turn_post St Xs Us good acc_ok after_in t ->
           forall (rw : ACRu.t) (cont_inv variant : BPs)
             (ch : REu.Continuation_handler.t) (re_h1 : REt) (no_h : NOt)
             (cm_h : CMt) (uacc_x : UAt) (y1 : ocaml_state)
             (inv1 : option BPs) (rebuilt1 : RBS) (y : ocaml_state),
             rec_up_exit_station cont ic re_h uacc_h n y0 rw cont_inv variant
               ch re_h1 no_h cm_h uacc_x y1 ->
             rec_up_next_station inv cont_inv cont
               (rec_up_rebuilt ch re_h1 no_h cm_h) rebuilt n y1 inv1 rebuilt1
               y ->
             ok St y
             /\ stays St y0 y
             /\ next (hist ++ [t]) uacc_x inv1 remaining1 rebuilt1 y.

(* What is asked at a call of the loop at the state [xl], with the turns
   [hist] and the loop's fuel [fl]. Nothing is asked of a call out of that
   fuel: the statement of the calls says that it does not return. *)
Fixpoint rec_up_loop_asks (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings)
    (Ss : ocaml_state -> switch_readings) (Wks : ocaml_state -> in_work)
    (Us : ocaml_state -> up_readings) (good : good_type)
    (covered : FlambdaTermLanguage.expr -> Prop) (answers_of : answers_of_type)
    (answers_ok : FlambdaTermLanguage.expr -> answers -> Prop)
    (acc_ok : ocaml_state -> UAt -> Prop) (A : asks_up_type)
    (s : ocaml_state) (uacc : UAt) (tenv : Typing_env.t)
    (names : list variable) (handlers_m : group_type)
    (body_m : FlambdaTermLanguage.expr) (after_in : answers) (n : nat) (no1 : NOt)
    (cm1 : CMt) (ue1 : UEt) (se_b : SEt) (fl : fuel)
    (hist : list rec_up_turn) (uacc_l : UAt) (inv : option BPs)
    (remaining : HMAP) (rebuilt : RBS) (xl : ocaml_state) {struct fl}
    : Prop :=
  match fl with
  | Out => True
  | More g' =>
    rec_up_turn_asks St Rs Xs Ss Wks Us good covered answers_of answers_ok
      acc_ok A handlers_m after_in n hist uacc_l inv remaining rebuilt xl
      (rec_up_loop_asks St Rs Xs Ss Wks Us good covered answers_of answers_ok
         acc_ok A s uacc tenv names handlers_m body_m after_in n no1 cm1 ue1
         se_b g')
    /\ forall (ip : BPs) (x2 : ocaml_state),
         rec_up_last_station remaining inv n xl ip x2 ->
         rec_up_k_asks St Rs Xs Ss Wks Us good covered answers_of answers_ok
           acc_ok A s uacc tenv names handlers_m body_m after_in n no1 cm1
           ue1 se_b hist xl ip rebuilt uacc_l x2
  end.

(* ======================================================================== *)
(* 4. The clause of [asks_up]                                               *)
(* ======================================================================== *)

(* The clause of [asks_up] at a recursive [Let_cont]; [A] is what it asks of
   the terms inside. For whatever the calls up to the loop return, it asks
   that binding the parameters of a handler keep the answers
   ([answers_stable]), that an answer send an exit by another continuation to
   one of the group only where it allows every ending of that exit
   ([answers_avoid]), and [rec_up_loop_asks] with no turn at every fuel. No
   statement of this folder gives this clause of a run of the compiler. *)
Definition let_cont_rec_asks_up_clause (St : states)
    (Rs : ocaml_state -> readings) (Xs : ocaml_state -> expr_readings)
    (Ss : ocaml_state -> switch_readings) (Wks : ocaml_state -> in_work)
    (Us : ocaml_state -> up_readings) (good : good_type)
    (covered : FlambdaTermLanguage.expr -> Prop) (answers_of : answers_of_type)
    (answers_ok : FlambdaTermLanguage.expr -> answers -> Prop)
    (acc_ok : ocaml_state -> UAt -> Prop) (A : asks_up_type)
    (s : ocaml_state) (uacc : UAt) (tenv : Typing_env.t) (se : SEt)
    (handlers_m : group_type) (body_m : FlambdaTermLanguage.expr) : Prop :=
  (* CR-someday mshinwell: The clause leaves out a term whose code is not
     closed. *)
  code_closed (Let_cont_recursive handlers_m body_m) = true
  /\ forall (rest : SEu.simplified_lets_and_let_conts_)
       (t : SEu.simplified_terminator_)
       (r : Simplify.decl.Removed_operations.t)
       (c at_unit_toplevel : bool) (hsmap : HMAP)
       (original_invariant_params invariant_extra_params : BPs) (se_b : SEt)
       (after : answers) (names : list variable) (n : nat) (no1 : NOt)
       (cm1 : CMt) (ue1 : UEt) (uacc_r : UAt) (v : ocaml_state),
       se_parts (Xs s) se
       = (SEu.Simplified_let_cont
            (one_recursive_group at_unit_toplevel hsmap
               original_invariant_params invariant_extra_params)
            rest,
          t, r, c) ->
       se_parts (Xs s) se_b = (rest, t, r, c) ->
       term_data (Rs s) (Xs s) (Ss s) (Wks s) good body_m tenv se_b ->
       answers_of s uacc tenv after ->
       answers_ok (Let_cont_recursive handlers_m body_m) after ->
       acc_ok s uacc ->
       uacc_names (Xs s) (Us s) uacc names ->
       rec_up_prefix_station uacc original_invariant_params hsmap n s no1 cm1
         ue1 uacc_r v ->
       (forall k : continuation,
          FlambdaContainerTypesSpec.lookup k handlers_m <> None ->
          answers_avoid k after)
       /\ (forall (k : continuation) (params_m : list variable)
             (metadata : handler_metadata) (h_m : FlambdaTermLanguage.expr),
             FlambdaContainerTypesSpec.lookup k handlers_m
             = Some (Handler params_m metadata h_m) ->
             answers_stable params_m after)
       /\ ok St v
       /\ stays St s v
       /\ forall g0 : fuel,
            rec_up_loop_asks St Rs Xs Ss Wks Us good covered answers_of
              answers_ok acc_ok A s uacc tenv names handlers_m body_m
              (rec_answers_inside handlers_m after) n no1 cm1 ue1 se_b g0 []
              uacc_r None hsmap KLu.empty v.

(* If [A] implies [A'] at every input, the clause at [A] implies the clause
   at [A']: [A] occurs in the clause only positively, at the handlers and at
   the body. *)
Definition let_cont_rec_asks_up_monotone_statement : Prop :=
  forall (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings)
    (Ss : ocaml_state -> switch_readings) (Wks : ocaml_state -> in_work)
    (Us : ocaml_state -> up_readings) (good : good_type)
    (covered : FlambdaTermLanguage.expr -> Prop) (answers_of : answers_of_type)
    (answers_ok : FlambdaTermLanguage.expr -> answers -> Prop)
    (acc_ok : ocaml_state -> UAt -> Prop) (A A' : asks_up_type),
    (forall (s : ocaml_state) (uacc : UAt) (tenv : Typing_env.t) (se : SEt)
       (e_m : FlambdaTermLanguage.expr),
       A s uacc tenv se e_m -> A' s uacc tenv se e_m) ->
    forall (s : ocaml_state) (uacc : UAt) (tenv : Typing_env.t) (se : SEt)
      (handlers_m : group_type) (body_m : FlambdaTermLanguage.expr),
      let_cont_rec_asks_up_clause St Rs Xs Ss Wks Us good covered answers_of
        answers_ok acc_ok A s uacc tenv se handlers_m body_m ->
      let_cont_rec_asks_up_clause St Rs Xs Ss Wks Us good covered answers_of
        answers_ok acc_ok A' s uacc tenv se handlers_m body_m.
