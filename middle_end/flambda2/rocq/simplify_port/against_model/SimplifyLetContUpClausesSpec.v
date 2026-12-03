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

(* CR mshinwell: the clause [let_cont_asks_up_clause], with
   [up_handler_asks] and the definitions after it, is a nest over the
   calls of the way up of a [Let_cont] that is not recursive
   (Simplify_let_cont_expr.v): the three stations of
   SimplifyLetContRebuildCallsSpec.v, taken by name, in the order of the
   compiler's text. It writes out no call of that way itself. ONE
   DEFINITION ([up_end_asks]) names two functions of the text of the
   accumulator ([Upwards_acc.creation_dacc], [Upwards_acc.flow_result]),
   each in an equation. It is a predicate of these proofs, and not a
   transcription of that text as a function (PROVENANCE.md has the row).
   This file has the MIT header of an original file: are more credits
   owed? *)

(* THE CLAUSES OF THE WAY UP OF A [Let_cont] THAT IS NOT RECURSIVE IN
   THE ONE CHOICE OF THE INDUCTION OVER A TERM
   (SimplifyExprInductionSpec.v): the data of such a [Let_cont]
   ([let_cont_data_of]), what it asks of its rebuilding
   ([let_cont_asks_up_clause]), and a relation of an accumulator and
   the answers with what an inlinable entry owes ([answers_related]).
   Definitions, and one statement: the clause of [asks_up] gives more
   of a larger predicate for the terms inside
   ([let_cont_asks_up_monotone_statement], proved in
   SimplifyLetContUpClausesProofs.v). The case of the induction at
   these clauses is stated in SimplifyLetContUpSpec.v.

   THE DATA ([let_cont_data_of]): the simplified expression reads as a
   [Let_cont] of ONE handler that is not recursive, no exception
   handler, with the mark "a single inlinable use", and the rest; the
   continuation of the handler reads as the continuation of the term;
   an expression that reads as the rest has the data of the body; the
   simplified handler has the data of the handler's term under some
   environment. A [Let_cont] of another shape has not these data.

   THE CLAUSE OF [asks_up] IS A NEST OVER THE CALLS OF THE WAY UP
   (SimplifyLetContRebuildCallsSpec.v), asked from the state of the
   outer call, of every accumulator-and-answers that the outer call
   may be given. The handler is rebuilt first, then the body, UNDER
   THE ANSWERS OF THE [Let_cont] WITH THE EXITS BY ITS CONTINUATION
   ANSWERED THROUGH THE HANDLER (the model's [answers_through]); the
   text enters the continuation as linearly used and inlinable
   between the two. The nest is no record of one run: it says, of
   EVERY values that the calls of a station returned, what holds
   there; it does not say that they returned.
   - Of the term: code is closed in the body.
   - AT THE REBUILDING OF THE HANDLER ([up_handler_asks]): the state has
     [ok], is one that the state of the outer call stays to, and holds
     what is given; the handler's term is covered and its data are read
     there; THE ACCUMULATOR, CLEARED,
     IS RELATED TO THE ANSWERS THROUGH THE HANDLER and has no name;
     the predicate for the terms inside, [acc_ok] and [answers_ok]
     hold there.
   - AT THE REBUILDING OF THE BODY, at whatever the handler's
     [up_post] hands ([up_body_asks]): the same of the body; THE
     ACCUMULATOR WITH THE CONTINUATION ENTERED IS RELATED TO THE
     ANSWERS THROUGH THE HANDLER.
   - AT THE END, at whatever the body's [up_post] hands
     ([up_end_asks]): the count of the continuation answers zero (A
     CONDITION THAT SELECTS A BRANCH: the text keeps the body and no
     [Let_cont]); the state has [ok], is one that the state where the
     body's [up_post] handed stays to, and holds what is handed; the
     accumulator handed has the upwards environment, the
     creation accumulator and the result of the flow analysis of the
     one given, [acc_ok], and the names given with those of the
     rebuilt body, which reads there as it read.

   WHAT THE CLAUSE TAKES AND DOES NOT SHOW. Each is asked of the calls
   of the run from the outer state; none is shown of a run of the
   compiler here:
   - the condition that selects the branch (a count of zero);
   - EVERY READING OF AN ACCUMULATOR ALONG THE PATH, and above all
     that the accumulator given to the body's rebuilding, in which the
     text has entered the rebuilt handler, is related to the answers
     through the handler ([answers_of] there): it says, in the one
     choice, what the entry owes ([answers_related]: the handler in
     the entry is a rebuilding of the handler's term under the
     environment that the application starts). The handler in the
     entry is not the one that its rebuilding handed back: the text
     puts lets and phantom bindings around it. NOTHING HERE SHOWS IT
     of that handler: a condition to be discharged;
   - [answers_ok] of the two terms inside under the answers through
     the handler; the data of the two terms inside at the later
     states.

   This file follows no file of the compiler: it names functions of
   the Rocq text of Simplify and writes out none of them. *)

From Stdlib Require Import ZArith List.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaValueSpec FlambdaSemanticsSpec FlambdaBindersSpec.
From OxCamlFlambda2Types Require Import FlambdaTypingEnv.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.Simplify_expr SimplifyPort.env.Upwards_acc.
From SimplifyPort.decl Require Apply_cont_rewrite_id Bound_parameters
  Continuation Continuation_extra_params_and_args Cost_metrics
  Name_occurrences Rebuilt_expr Simplified_expr Upwards_acc Upwards_env.
From SimplifyPortAgainstModel Require Import FlambdaModelExitsSpec.
From SimplifyPortAgainstModel Require Import SimplifyExprInductionSpec
  SimplifyLetContRebuildCallsSpec.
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
Local Abbreviation asks_up_type :=
  (ocaml_state -> UAt -> Typing_env.t -> SEt -> FlambdaModel.expr -> Prop).

(* ======================================================================== *)
(* 1. The data of a [Let_cont] that is not recursive                        *)
(* ======================================================================== *)

(* THE DATA, under the readings [X] of a state, given the data [D_h] of
   the handler's term and [D_b] of the body. *)
Definition let_cont_data_of (X : expr_readings) (D_h D_b : inner_data)
    (tenv : Typing_env.t) (k : continuation) (h : continuation_handler)
    (body : FlambdaModel.expr) (se : SEt) : Prop :=
  exists (rest : SEu.simplified_lets_and_let_conts_)
    (t : SEu.simplified_terminator_)
    (r : SimplifyPort.decl.Removed_operations.t) (c at_unit_toplevel : bool)
    (cont : Kc) (params0 : BPs) (sh : SEt) (is_cold0 : bool)
    (epa0 iepa0 : EPAt) (rewrite_ids : RIDs)
    (original_invariant_params invariant_extra_params : BPs) (se_b : SEt)
    (target : Typing_env.t),
    se_parts X se
    = (SEu.Simplified_let_cont
         (one_inlinable_handler at_unit_toplevel cont params0 sh is_cold0
            epa0 iepa0 rewrite_ids original_invariant_params
            invariant_extra_params)
         rest,
       t, r, c)
    /\ se_parts X se_b = (rest, t, r, c)
    /\ cont_of X cont = k
    /\ D_b tenv se_b
    /\ D_h target sh.

(* ======================================================================== *)
(* 2. The nest of the clause of [asks_up]                                   *)
(* ======================================================================== *)

(* THE ANSWERS UNDER WHICH THE TWO TERMS INSIDE ARE REBUILT: those of
   the [Let_cont], with the exits by its continuation answered through
   its handler. *)
Definition answers_inside (k : continuation) (h : continuation_handler)
    (after : answers) : answers :=
  answers_through k (handler_params h) (handler_metadata_of h)
    (handler_term h) after.

(* WHAT THE TWO TERMS INSIDE ARE REBUILT AT: the term, under an
   environment and the answers inside, no name so far. *)
Definition inside_world (tenv : Typing_env.t) (after_in : answers)
    (e_m : FlambdaModel.expr) : up_world :=
  {| uw_tenv := tenv; uw_after := after_in; uw_names := [];
     uw_term := e_m |}.

(* AT THE END, at the state [x] where the calls of the end returned the
   accumulator [uacc_e], after the body's rebuilding handed [re_b] and
   [uacc_e0] at the state [x0]: the state has [ok], is one that [x0]
   stays to, and holds what is handed; the accumulator handed has the
   upwards environment, the creation accumulator and the result of the
   flow analysis of the one given, and [acc_ok]; the rebuilt body reads
   there as it read, and the accumulator has the names given with
   those of the rebuilt body. *)
Definition up_end_asks (St : states) (Xs : ocaml_state -> expr_readings)
    (Us : ocaml_state -> up_readings)
    (acc_ok : ocaml_state -> UAt -> Prop) (s : ocaml_state) (uacc : UAt)
    (names : list variable) (x0 : ocaml_state) (re_b : REt) (uacc_e0 : UAt)
    (x : ocaml_state) (uacc_e : UAt) : Prop :=
  ok St x
  /\ stays St x0 x
  /\ held St x (re_b, uacc_e)
  /\ ue_of (Xs x) uacc_e = ue_of (Xs s) uacc
  /\ SimplifyPort.env.Upwards_acc.creation_dacc (ua_text (Xs x) uacc_e)
     = SimplifyPort.env.Upwards_acc.creation_dacc (ua_text (Xs s) uacc)
  /\ SimplifyPort.env.Upwards_acc.flow_result (ua_text (Xs x) uacc_e)
     = SimplifyPort.env.Upwards_acc.flow_result (ua_text (Xs s) uacc)
  /\ acc_ok x uacc_e
  /\ forall e' : FlambdaModel.expr,
       rebuilt_reads (Xs x0) re_b e' ->
       uacc_names (Xs x0) (Us x0) uacc_e0
         ([] ++ free_variables_of_expr e') ->
       rebuilt_reads (Xs x) re_b e'
       /\ uacc_names (Xs x) (Us x) uacc_e
            (names ++ free_variables_of_expr e').

(* AT THE REBUILDING OF THE BODY, at the state [w] where the calls
   after the handler's rebuilding returned the accumulator [uacc_b2]:
   the state has [ok], is one that the state [v'] where the handler's
   rebuilding handed back stays to, and holds what is given; the body is
   covered and its data are read there; THE ACCUMULATOR IS RELATED TO
   THE ANSWERS INSIDE, has [acc_ok] and no name; [answers_ok] and the
   predicate for the terms inside hold of the body; and at whatever
   the body's [up_post] hands, at every fuel: the count of the
   continuation answers zero, and [up_end_asks] of what the calls of
   the end return. *)
Definition up_body_asks (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings)
    (Ss : ocaml_state -> switch_readings) (Wks : ocaml_state -> in_work)
    (Us : ocaml_state -> up_readings) (good : good_type)
    (covered : FlambdaModel.expr -> Prop) (answers_of : answers_of_type)
    (answers_ok : FlambdaModel.expr -> answers -> Prop)
    (acc_ok : ocaml_state -> UAt -> Prop) (A : asks_up_type)
    (s : ocaml_state) (uacc : UAt) (tenv : Typing_env.t)
    (names : list variable) (body_m : FlambdaModel.expr)
    (after_in : answers) (cont : Kc) (no1 : NOt) (cm1 : CMt) (ue1 : UEt)
    (se_b : SEt) (v' w : ocaml_state) (uacc_b2 : UAt) : Prop :=
  ok St w
  /\ stays St v' w
  /\ held St w (se_b, uacc_b2)
  /\ covered body_m
  /\ term_data (Rs w) (Xs w) (Ss w) (Wks w) good body_m tenv se_b
  /\ A w uacc_b2 tenv se_b body_m
  /\ acc_ok w uacc_b2
  /\ answers_of w uacc_b2 tenv after_in
  /\ answers_ok body_m after_in
  /\ uacc_names (Xs w) (Us w) uacc_b2 []
  /\ forall (x0 : ocaml_state) (re_b : REt) (uacc_e0 : UAt) (p : nat),
       ok St x0 ->
       stays St w x0 ->
       up_post St Xs Us good acc_ok (inside_world tenv after_in body_m) w
         se_b uacc_b2 x0 re_b uacc_e0 ->
       count_zero_at cont uacc_e0 p x0
       /\ forall (x : ocaml_state) (uacc_e : UAt),
            end_station cont no1 cm1 ue1 uacc_e0 p x0 x uacc_e ->
            up_end_asks St Xs Us acc_ok s uacc names x0 re_b uacc_e0 x
              uacc_e.

(* AT THE REBUILDING OF THE HANDLER, at the state [v] where the first
   calls returned the cleared accumulator [uacc2]: the state has [ok],
   is one that the state of the outer call stays to, and holds what is
   given; the handler's term is covered and its data are read there
   under [target]; THE ACCUMULATOR IS RELATED TO THE ANSWERS INSIDE, has
   [acc_ok] and no name; [answers_ok] and the predicate for the terms
   inside hold of the handler's term; and at whatever the handler's
   [up_post] hands, at every fuel, [up_body_asks] of what the calls to
   the body's rebuilding return. *)
Definition up_handler_asks (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings)
    (Ss : ocaml_state -> switch_readings) (Wks : ocaml_state -> in_work)
    (Us : ocaml_state -> up_readings) (good : good_type)
    (covered : FlambdaModel.expr -> Prop) (answers_of : answers_of_type)
    (answers_ok : FlambdaModel.expr -> answers -> Prop)
    (acc_ok : ocaml_state -> UAt -> Prop) (A : asks_up_type)
    (s : ocaml_state) (uacc : UAt) (tenv : Typing_env.t)
    (names : list variable) (h_m : continuation_handler)
    (body_m : FlambdaModel.expr) (after_in : answers) (cont : Kc)
    (at_unit_toplevel : bool) (rewrite_ids : RIDs) (is_cold0 : bool)
    (no1 : NOt) (cm1 : CMt) (ue1 : UEt) (params : BPs) (epa : EPAt)
    (sh se_b : SEt) (target : Typing_env.t) (v : ocaml_state) (uacc2 : UAt)
    : Prop :=
  ok St v
  /\ stays St s v
  /\ held St v (sh, uacc2)
  /\ covered (handler_term h_m)
  /\ term_data (Rs v) (Xs v) (Ss v) (Wks v) good (handler_term h_m) target sh
  /\ A v uacc2 target sh (handler_term h_m)
  /\ acc_ok v uacc2
  /\ answers_of v uacc2 target after_in
  /\ answers_ok (handler_term h_m) after_in
  /\ uacc_names (Xs v) (Us v) uacc2 []
  /\ forall (v' : ocaml_state) (re_h : REt) (uacc_h : UAt) (m : nat)
       (w : ocaml_state) (uacc_b2 : UAt),
       ok St v' ->
       stays St v v' ->
       up_post St Xs Us good acc_ok
         (inside_world target after_in (handler_term h_m)) v sh uacc2 v'
         re_h uacc_h ->
       body_station cont at_unit_toplevel rewrite_ids is_cold0 params epa
         re_h uacc_h m v' w uacc_b2 ->
       up_body_asks St Rs Xs Ss Wks Us good covered answers_of answers_ok
         acc_ok A s uacc tenv names body_m after_in cont no1 cm1 ue1 se_b v'
         w uacc_b2.

(* ======================================================================== *)
(* 3. The clause of [asks_up]                                               *)
(* ======================================================================== *)

(* THE CLAUSE OF [asks_up] AT A [Let_cont] THAT IS NOT RECURSIVE; [A] is
   what the terms inside ask. Code is closed in the body. And for
   every parts that the simplified expression reads as, with the data
   of the two terms inside, every answers and names that the outer
   call may be given with the accumulator, and every fuel:
   [up_handler_asks] of what the first calls return. *)
Definition let_cont_asks_up_clause (St : states)
    (Rs : ocaml_state -> readings) (Xs : ocaml_state -> expr_readings)
    (Ss : ocaml_state -> switch_readings) (Wks : ocaml_state -> in_work)
    (Us : ocaml_state -> up_readings) (good : good_type)
    (covered : FlambdaModel.expr -> Prop) (answers_of : answers_of_type)
    (answers_ok : FlambdaModel.expr -> answers -> Prop)
    (acc_ok : ocaml_state -> UAt -> Prop) (A : asks_up_type)
    (s : ocaml_state) (uacc : UAt) (tenv : Typing_env.t) (se : SEt)
    (k_m : continuation) (h_m : continuation_handler)
    (body_m : FlambdaModel.expr) : Prop :=
  code_closed body_m = true
  /\ forall (rest : SEu.simplified_lets_and_let_conts_)
       (t : SEu.simplified_terminator_)
       (r : SimplifyPort.decl.Removed_operations.t)
       (c at_unit_toplevel : bool) (cont : Kc) (params0 : BPs) (sh : SEt)
       (is_cold0 : bool) (epa0 iepa0 : EPAt) (rewrite_ids : RIDs)
       (original_invariant_params invariant_extra_params : BPs) (se_b : SEt)
       (target : Typing_env.t) (after : answers) (names : list variable)
       (n : nat) (no1 : NOt) (cm1 : CMt) (ue1 : UEt) (params : BPs)
       (epa : EPAt) (v : ocaml_state) (uacc2 : UAt),
       se_parts (Xs s) se
       = (SEu.Simplified_let_cont
            (one_inlinable_handler at_unit_toplevel cont params0 sh is_cold0
               epa0 iepa0 rewrite_ids original_invariant_params
               invariant_extra_params)
            rest,
          t, r, c) ->
       se_parts (Xs s) se_b = (rest, t, r, c) ->
       cont_of (Xs s) cont = k_m ->
       term_data (Rs s) (Xs s) (Ss s) (Wks s) good body_m tenv se_b ->
       term_data (Rs s) (Xs s) (Ss s) (Wks s) good (handler_term h_m) target
         sh ->
       answers_of s uacc tenv after ->
       answers_ok (Let_cont_non_recursive k_m h_m body_m) after ->
       acc_ok s uacc ->
       uacc_names (Xs s) (Us s) uacc names ->
       handler_station uacc original_invariant_params params0 epa0 iepa0 n s
         no1 cm1 ue1 params epa v uacc2 ->
       up_handler_asks St Rs Xs Ss Wks Us good covered answers_of answers_ok
         acc_ok A s uacc tenv names h_m body_m (answers_inside k_m h_m after)
         cont at_unit_toplevel rewrite_ids is_cold0 no1 cm1 ue1 params epa
         sh se_b target v uacc2.

(* THE CLAUSE GIVES MORE OF A LARGER [A]: [A] occurs in it at the handler and
   at the body only, and only positively, not in an implication antecedent. *)
Definition let_cont_asks_up_monotone_statement : Prop :=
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
      (k_m : continuation) (h_m : continuation_handler)
      (body_m : FlambdaModel.expr),
      let_cont_asks_up_clause St Rs Xs Ss Wks Us good covered answers_of
        answers_ok acc_ok A s uacc tenv se k_m h_m body_m ->
      let_cont_asks_up_clause St Rs Xs Ss Wks Us good covered answers_of
        answers_ok acc_ok A' s uacc tenv se k_m h_m body_m.

(* ======================================================================== *)
(* 4. A relation of an accumulator and the answers, for the one choice      *)
(* ======================================================================== *)

(* THE ACCUMULATOR IS RELATED TO THE ANSWERS, AND EACH INLINABLE ENTRY
   HAS WHAT THE WAY UP OF ITS APPLICATION TAKES: for one map
   [handler_of] of the handlers, the landed [uacc_relates]; and for
   each continuation that the upwards environment has a handler to
   inline for (with all its parameters, or with those that a rewrite
   keeps), there are an environment of a use, arguments and an
   environment [target] such that the application starts the handler
   ([application_starts], at [good] on both sides), the answers are
   stable in the handler's parameters, and the handler in the entry is
   a rebuilding of the handler's term under [target] and the answers
   ([rebuilt_under]). The environment of the outer call is not read. *)
Definition answers_related (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings) (Us : ocaml_state -> up_readings)
    (Ws : ocaml_state -> rewrite_readings)
    (Is : ocaml_state -> inline_readings) (good : good_type)
    (s : ocaml_state) (uacc : UAt) (tenv : Typing_env.t) (after : answers)
    : Prop :=
  exists handler_of : Kc -> continuation_handler,
    uacc_relates (Rs s) (Xs s) (Us s) (Ws s) (Is s) handler_of uacc after
    /\ forall (k : Kc) (kept_params : list variable)
         (kept_kinds : list flambda_kind) (handler' : FlambdaModel.expr),
         inlined_to (Xs s) (Us s) (Is s) uacc k kept_params kept_kinds
           handler' ->
         exists (target tenv_use : Typing_env.t) (args : list simple),
           application_starts good good (handler_params (handler_of k))
             (handler_metadata_of (handler_of k)) tenv_use args target
           /\ answers_stable (handler_params (handler_of k)) after
           /\ rebuilt_under good target after (handler_body (handler_of k))
                handler'.
