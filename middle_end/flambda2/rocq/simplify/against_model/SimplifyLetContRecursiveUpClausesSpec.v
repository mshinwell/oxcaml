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

(* THE CLAUSES OF THE WAY UP OF A RECURSIVE [Let_cont] IN THE ONE
   CHOICE OF THE INDUCTION OVER A TERM (SimplifyExprInductionSpec.v):
   the data of such a [Let_cont] ([let_cont_rec_data_of]) and what it
   asks of its rebuilding ([let_cont_rec_asks_up_clause]).
   Definitions, and one statement: the clause of [asks_up] gives more
   of a larger predicate for the terms inside
   ([let_cont_rec_asks_up_monotone_statement], proved in
   SimplifyLetContRecursiveUpClausesProofs.v). The case of the
   induction at these clauses is stated in
   SimplifyLetContRecursiveUpSpec.v.

   THE DATA ([let_cont_rec_data_of]): the simplified expression reads
   as a [Let_cont] of ONE RECURSIVE GROUP and the rest; an expression
   that reads as the rest has the data of the body. The handlers of
   the group are in a map of the compiler, which has no reading here:
   THE DATA SAY NOTHING OF THEM, and the clause of [asks_up] asks
   their data where the loop takes each. A [Let_cont] of another
   shape (several groups; a group that is not recursive) has not
   these data.

   THE CLAUSE OF [asks_up] IS A NEST OVER THE CALLS OF THE WAY UP
   (the stations of SimplifyLetContRecursiveRebuildCallsSpec.v),
   asked from the state of the outer call, of every
   accumulator-and-answers that the outer call may be given. The
   handlers are rebuilt first, in the order in which the loop takes
   them, then the body, EACH UNDER THE ANSWERS OF THE [Let_cont] BUT
   FOR THE EXITS BY THE CONTINUATIONS OF THE GROUP, WHERE THE REBUILT
   TERM LEAVES AS THE TERM DOES (the model's [answers_same_among]).
   The nest is no record of one run: it says, of EVERY values that
   the calls of a station returned, what holds there; it does not
   say that they returned.
   - Of the term: its code is closed.
   - AT THE CALL OF THE LOOP, after the rewrites are made: the
     answers avoid each continuation of the group and are stable in
     the parameters of each handler (what the model's rule takes of the
     answers); the state has [ok] and is one that the state of the outer
     call stays to.
   - AT A CALL OF THE LOOP ([rec_up_loop_asks]), BY RECURSION ON THE
     LOOP'S FUEL, with the turns made so far ([rec_up_turn]):
     . WHERE THE LOOP TAKES A HANDLER ([rec_up_turn_asks]): its
       continuation reads as one of the group; the state of the call
       of [rebuild_expr] on it has [ok], is one that the state of that
       call of the loop stays to, and holds what is given; the handler's
       term is covered and ITS DATA ARE READ
       THERE UNDER AN ENVIRONMENT [target]; the accumulator, cleared,
       is related to the answers inside and has no name; the
       predicate for the terms inside, [acc_ok] and [answers_ok]
       hold; and at whatever the handler's [up_post] hands, at the
       state of the next call of the loop: [ok], a state that the state
       where it handed stays to, and [rec_up_loop_asks] one unit of fuel
       lower, with this turn added;
     . WHERE NONE IS LEFT ([rec_up_k_asks]), at the state where the
       body's [rebuild_expr] is called: the same of the body under
       the environment of the [Let_cont]; and at whatever the body's
       [up_post] hands, AT THE END ([rec_up_end_asks]): the state has
       [ok], is one that the state where the body's [up_post] handed
       stays to, and holds what is handed; the accumulator
       has the upwards environment, the creation accumulator and the
       result of the flow analysis of the one given, and [acc_ok];
       and THE EXPRESSION MADE READS AS
       A RECURSIVE [Let_cont] OF SOME GROUP AROUND THE REBUILT BODY,
       of which: the accumulator has the names given with those of
       that term; its code is closed; it binds nothing static if the
       group binds nothing static, and no continuation that the
       group does not bind; EVERY ENTRY INTO A HANDLER THAT WAS
       REBUILT STARTS IT UNDER ITS ENVIRONMENT (the model's
       [entries_admit]); and EACH HANDLER THAT WAS REBUILT HAS IN IT
       A HANDLER OF THE SAME CONTINUATION, PARAMETERS AND METADATA
       THAT IS A REBUILDING OF ITS TERM (the model's
       [handlers_rebuilt]), where a handler that the loop took has
       the environment of its turn and another has none
       ([up_target_after]).

   WHAT THE CLAUSE TAKES AND DOES NOT SHOW. Each is asked of the calls
   of the run from the outer state; none is shown of a run of the
   compiler here:
   - EVERY FACT OF THE STATES along the path, EVERY READING OF AN
     ACCUMULATOR, and the data of the terms inside at the later
     states;
   - what the model's rule takes of the answers ([answers_avoid],
     [answers_stable]) and [answers_ok] of the terms inside under
     the answers inside;
   - THE GROUP THAT THE EXPRESSION MADE READS AS, AND
     [handlers_rebuilt] OF IT: A CONDITION TO BE DISCHARGED. The
     handler that the text puts in the group is not the one that its
     rebuilding handed back: the text puts lets and phantom bindings
     around it, and gives it the parameters that the rewrite of its
     continuation keeps. That it is a rebuilding of the handler's
     term WITH THE SAME PARAMETERS AND METADATA is asked, and
     nothing here shows it. The model's rule does not cover a handler
     that loses parameters or gains some (FlambdaModelExitsSpec.v
     says so where it states the rule);
   - THE ENTRIES ([entries_admit]): A CONDITION TO BE DISCHARGED, as
     on the way down (SimplifyLetContRecursiveClausesSpec.v).
   NOT COVERED: a simplified expression of another shape.

   This file names functions of the Rocq text of Simplify and writes
   out none of them. ITS NEST NAMES THE STATIONS IN THE ORDER OF THE
   PATH OF THAT TEXT: the CR above is for that. *)

From Stdlib Require Import ZArith List.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaMapSpec FlambdaValueSpec FlambdaSemanticsSpec FlambdaBindersSpec.
From OxCamlFlambda2Types Require Import FlambdaTypingEnv.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.Simplify_expr SimplifyPort.env.Upwards_acc.
From SimplifyPort.decl Require Apply_cont_rewrite_id Bound_parameters
  Continuation Continuation_extra_params_and_args Cost_metrics
  Name_occurrences Rebuilt_expr Simplified_expr Upwards_acc Upwards_env.
From SimplifyPortAgainstModel Require Import FlambdaModelExitsSpec.
From SimplifyPortAgainstModel Require Import SimplifyExprInductionSpec
  SimplifyLetContRebuildCallsSpec SimplifyLetContUpClausesSpec
  SimplifyLetContRecursiveRebuildCallsSpec.
(* The names of the states, last. *)
From SimplifyPortAgainstModel Require Import SimplifyStatesSpec
  SimplifyCodesDecl SimplifyReachedSpec SimplifyTextCallsSpec.
Import ListNotations.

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
Local Abbreviation HMAP := (KMu.t SEu.simplified_handler_).
Local Abbreviation RBS := (KLu.t LCu.rebuilt_handler).
Local Abbreviation group_type :=
  (list (continuation * continuation_handler)).
Local Abbreviation asks_up_type :=
  (ocaml_state -> UAt -> Typing_env.t -> SEt -> FlambdaModel.expr -> Prop).

(* ======================================================================== *)
(* 1. The data of a recursive [Let_cont]                                    *)
(* ======================================================================== *)

(* THE DATA, under the readings [X] of a state, given the data [D_b]
   of the body. The data [D_hs] of the handlers' terms are not read:
   the handlers are in a map of the compiler. *)
Definition let_cont_rec_data_of (X : expr_readings)
    (D_hs : continuation -> inner_data) (D_b : inner_data)
    (tenv : Typing_env.t) (handlers : group_type) (body : FlambdaModel.expr)
    (se : SEt) : Prop :=
  exists (rest : SEu.simplified_lets_and_let_conts_)
    (t : SEu.simplified_terminator_)
    (r : SimplifyPort.decl.Removed_operations.t) (c at_unit_toplevel : bool)
    (hsmap : HMAP) (original_invariant_params invariant_extra_params : BPs)
    (se_b : SEt),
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

(* ONE TURN OF THE LOOP: the continuation taken ([ut_cont]) and how it
   reads ([ut_k]); the parameters, the metadata and the term of its
   handler in the group; the environment under which the handler is
   rebuilt; the simplified handler; the state and the accumulator of
   the call of [rebuild_expr] on it; the state, the rebuilt
   expression and the accumulator that it handed. *)
Record rec_up_turn : Type := {
  ut_cont : Kc;
  ut_k : continuation;
  ut_params : list variable;
  ut_metadata : handler_metadata;
  ut_term : FlambdaModel.expr;
  ut_target : Typing_env.t;
  ut_sh : SEt;
  ut_x2 : ocaml_state;
  ut_uacc2 : UAt;
  ut_y0 : ocaml_state;
  ut_re_h : REt;
  ut_uacc_h : UAt
}.

(* What the rebuilding of the handler of a turn handed: [up_post]
   (SimplifyExprInductionSpec.v) of the handler's term under the
   environment of the turn and the answers inside. *)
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

(* THE ENVIRONMENTS AFTER THE TURNS: a continuation that has a turn
   has the environment of that turn; another has none. *)
Definition up_target_after (hist : list rec_up_turn) (k : continuation)
    : option Typing_env.t :=
  match up_turn_of k hist with
  | Some t => Some (ut_target t)
  | None => None
  end.

(* ======================================================================== *)
(* 3. The nest of the clause of [asks_up]                                   *)
(* ======================================================================== *)

(* THE ANSWERS UNDER WHICH THE HANDLERS AND THE BODY ARE REBUILT:
   those of the [Let_cont], but for the exits by the continuations of
   the group, where the rebuilt term leaves as the term does. *)
Definition rec_answers_inside (handlers_m : group_type) (after : answers)
    : answers :=
  answers_same_among (map fst handlers_m) after.

(* AT THE END, at the state [x] where the calls of the end returned
   the expression [re_e] and the accumulator [uacc_e], after the
   body's rebuilding handed [re_b] and [uacc_e0] at the state [x0],
   with the turns [hist]. *)
Definition rec_up_end_asks (St : states) (Xs : ocaml_state -> expr_readings)
    (Us : ocaml_state -> up_readings) (good : good_type)
    (acc_ok : ocaml_state -> UAt -> Prop) (s : ocaml_state) (uacc : UAt)
    (tenv : Typing_env.t) (names : list variable) (handlers_m : group_type)
    (body_m : FlambdaModel.expr) (after_in : answers)
    (hist : list rec_up_turn) (x0 : ocaml_state) (re_b : REt)
    (uacc_e0 : UAt) (x : ocaml_state) (re_e : REt) (uacc_e : UAt) : Prop :=
  ok St x
  /\ stays St x0 x
  /\ held St x (re_e, uacc_e)
  /\ ue_of (Xs x) uacc_e = ue_of (Xs s) uacc
  /\ SimplifyPort.env.Upwards_acc.creation_dacc (ua_text (Xs x) uacc_e)
     = SimplifyPort.env.Upwards_acc.creation_dacc (ua_text (Xs s) uacc)
  /\ SimplifyPort.env.Upwards_acc.flow_result (ua_text (Xs x) uacc_e)
     = SimplifyPort.env.Upwards_acc.flow_result (ua_text (Xs s) uacc)
  /\ acc_ok x uacc_e
  /\ forall body' : FlambdaModel.expr,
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
               FlambdaMapSpec.lookup k handlers_m = None ->
               FlambdaMapSpec.lookup k handlers' = None)
         /\ entries_admit good tenv (up_target_after hist) handlers_m body_m
         /\ handlers_rebuilt good (up_target_after hist) after_in handlers_m
              handlers'.

(* WHERE THE LOOP HAS NO HANDLER LEFT, at the state [x2] where its
   continuation is called on the invariant parameters [ip], the
   handlers rebuilt [rebuilt] and the accumulator [uacc_k], from a
   call of the loop at the state [xl] with the turns [hist]. *)
Definition rec_up_k_asks (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings)
    (Ss : ocaml_state -> switch_readings) (Wks : ocaml_state -> in_work)
    (Us : ocaml_state -> up_readings) (good : good_type)
    (covered : FlambdaModel.expr -> Prop) (answers_of : answers_of_type)
    (answers_ok : FlambdaModel.expr -> answers -> Prop)
    (acc_ok : ocaml_state -> UAt -> Prop) (A : asks_up_type)
    (s : ocaml_state) (uacc : UAt) (tenv : Typing_env.t)
    (names : list variable) (handlers_m : group_type)
    (body_m : FlambdaModel.expr) (after_in : answers) (n : nat) (no1 : NOt)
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

(* WHERE THE LOOP TAKES A HANDLER, at a call of the loop at the state
   [xl] with the turns [hist]; [next] is what the next call of the
   loop asks. *)
Definition rec_up_turn_asks (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings)
    (Ss : ocaml_state -> switch_readings) (Wks : ocaml_state -> in_work)
    (Us : ocaml_state -> up_readings) (good : good_type)
    (covered : FlambdaModel.expr -> Prop) (answers_of : answers_of_type)
    (answers_ok : FlambdaModel.expr -> answers -> Prop)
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
      (h_m : FlambdaModel.expr) (target : Typing_env.t),
      FlambdaMapSpec.lookup (cont_of (Xs x2) cont) handlers_m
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

(* AT A CALL OF THE LOOP, at the state [xl], with the turns [hist] and
   the loop's fuel [fl]. Of a call out of that fuel nothing is asked:
   the statement of the calls says that such a call does not
   return. *)
Fixpoint rec_up_loop_asks (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings)
    (Ss : ocaml_state -> switch_readings) (Wks : ocaml_state -> in_work)
    (Us : ocaml_state -> up_readings) (good : good_type)
    (covered : FlambdaModel.expr -> Prop) (answers_of : answers_of_type)
    (answers_ok : FlambdaModel.expr -> answers -> Prop)
    (acc_ok : ocaml_state -> UAt -> Prop) (A : asks_up_type)
    (s : ocaml_state) (uacc : UAt) (tenv : Typing_env.t)
    (names : list variable) (handlers_m : group_type)
    (body_m : FlambdaModel.expr) (after_in : answers) (n : nat) (no1 : NOt)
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

(* THE CLAUSE OF [asks_up] AT A RECURSIVE [Let_cont]; [A] is what the
   terms inside ask. The code of the term is closed. And for every
   parts that the simplified expression reads as, with the data of
   the body, every answers and names that the outer call may be given
   with the accumulator, and every fuel: at whatever the first calls
   return, the answers avoid each continuation of the group and are
   stable in the parameters of each handler; the state has [ok] and is
   one that the state at which the clause is asked stays to; and
   [rec_up_loop_asks] there at every fuel of the
   loop, with no turn. *)
Definition let_cont_rec_asks_up_clause (St : states)
    (Rs : ocaml_state -> readings) (Xs : ocaml_state -> expr_readings)
    (Ss : ocaml_state -> switch_readings) (Wks : ocaml_state -> in_work)
    (Us : ocaml_state -> up_readings) (good : good_type)
    (covered : FlambdaModel.expr -> Prop) (answers_of : answers_of_type)
    (answers_ok : FlambdaModel.expr -> answers -> Prop)
    (acc_ok : ocaml_state -> UAt -> Prop) (A : asks_up_type)
    (s : ocaml_state) (uacc : UAt) (tenv : Typing_env.t) (se : SEt)
    (handlers_m : group_type) (body_m : FlambdaModel.expr) : Prop :=
  code_closed (Let_cont_recursive handlers_m body_m) = true
  /\ forall (rest : SEu.simplified_lets_and_let_conts_)
       (t : SEu.simplified_terminator_)
       (r : SimplifyPort.decl.Removed_operations.t)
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
          FlambdaMapSpec.lookup k handlers_m <> None ->
          answers_avoid k after)
       /\ (forall (k : continuation) (params_m : list variable)
             (metadata : handler_metadata) (h_m : FlambdaModel.expr),
             FlambdaMapSpec.lookup k handlers_m
             = Some (Handler params_m metadata h_m) ->
             answers_stable params_m after)
       /\ ok St v
       /\ stays St s v
       /\ forall g0 : fuel,
            rec_up_loop_asks St Rs Xs Ss Wks Us good covered answers_of
              answers_ok acc_ok A s uacc tenv names handlers_m body_m
              (rec_answers_inside handlers_m after) n no1 cm1 ue1 se_b g0 []
              uacc_r None hsmap KLu.empty v.

(* THE CLAUSE GIVES MORE OF A LARGER [A]: [A] occurs in it at the handlers and
   at the body only, and only positively, not in an implication antecedent. *)
Definition let_cont_rec_asks_up_monotone_statement : Prop :=
  forall (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings)
    (Ss : ocaml_state -> switch_readings) (Wks : ocaml_state -> in_work)
    (Us : ocaml_state -> up_readings) (good : good_type)
    (covered : FlambdaModel.expr -> Prop) (answers_of : answers_of_type)
    (answers_ok : FlambdaModel.expr -> answers -> Prop)
    (acc_ok : ocaml_state -> UAt -> Prop) (A A' : asks_up_type),
    (forall (s : ocaml_state) (uacc : UAt) (tenv : Typing_env.t) (se : SEt)
       (e_m : FlambdaModel.expr),
       A s uacc tenv se e_m -> A' s uacc tenv se e_m) ->
    forall (s : ocaml_state) (uacc : UAt) (tenv : Typing_env.t) (se : SEt)
      (handlers_m : group_type) (body_m : FlambdaModel.expr),
      let_cont_rec_asks_up_clause St Rs Xs Ss Wks Us good covered answers_of
        answers_ok acc_ok A s uacc tenv se handlers_m body_m ->
      let_cont_rec_asks_up_clause St Rs Xs Ss Wks Us good covered answers_of
        answers_ok acc_ok A' s uacc tenv se handlers_m body_m.
