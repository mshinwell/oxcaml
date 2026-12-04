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

(* CR mshinwell: the clause [let_cont_kept_asks_up_clause], with
   [up_kept_handler_asks] and the two definitions before it, is a nest
   over the calls of the way up of a [Let_cont] that is not recursive
   and is kept (Simplify_let_cont_expr.v): the station
   [handler_station] of SimplifyLetContRebuildCallsSpec.v and the
   three stations and the two conditions of
   SimplifyLetContKeptRebuildCallsSpec.v, taken by name, in the order
   of the path of that text. It writes out no call of that text
   itself (the calls are in the stations, whose files have their own
   CR). ONE DEFINITION ([up_kept_end_asks]) names two functions of
   the text of the accumulator ([Upwards_acc.creation_dacc],
   [Upwards_acc.flow_result]), each in an equation. It is a predicate
   of these proofs, and no transcription of that text as a function.
   That file follows
   middle_end/flambda2/simplify/simplify_let_cont_expr.ml (Git blob
   1e6776fc47b1065bac6f7441cda8d138509731a2), a file under the
   compiler's licence (LGPL-2.1 with the special exception on linking,
   the file LICENSE at the root of this repository). The head above
   is the MIT head of this folder. Which notice should this file
   carry: the donor's head, this one, or both with separately scoped
   notices? *)

(* THE CLAUSES OF THE WAY UP OF A [Let_cont] THAT IS NOT RECURSIVE AND
   IS KEPT, FOR THE INDUCTION OVER A TERM
   (SimplifyExprInductionSpec.v): the data of such a [Let_cont]
   ([let_cont_kept_data_of]) and what it asks of its rebuilding
   ([let_cont_kept_asks_up_clause]). Definitions, and one statement:
   the clause gives more of a larger predicate for the terms inside
   ([let_cont_kept_asks_up_monotone_statement], proved in
   SimplifyLetContKeptUpClausesProofs.v). The case of the induction
   at these clauses is stated in SimplifyLetContKeptUpSpec.v.

   THE ONE CHOICE OF THE INDUCTION (SimplifyExprCorrectSpec.v) HAS
   THESE CLAUSES BESIDE those of SimplifyLetContUpClausesSpec.v (a
   handler inlined at its one use): its data are one form OR the
   other, and its arm of [asks_up] asks the two clauses.

   THE DATA ([let_cont_kept_data_of]): the simplified expression reads
   as a [Let_cont] of ONE handler that is not recursive, no exception
   handler, WITHOUT the mark "a single inlinable use", and the rest;
   the continuation of the handler reads as the continuation of the
   term; an expression that reads as the rest has the data of the
   body; the simplified handler has the data of the handler's term
   under some environment; and THE BODY'S EXITS BY THE CONTINUATION
   ADMIT THAT ENVIRONMENT (the model's [exits_admit], at [good] on
   both sides: an exit of the body by the continuation, with values
   that the handler accepts, starts the handler under that
   environment). That last part is a fact of the way down, of the
   join of the environments of the uses. NOTHING HERE SHOWS IT.

   THE CLAUSE OF [asks_up] IS A NEST OVER THE CALLS OF THE WAY UP
   (SimplifyLetContKeptRebuildCallsSpec.v), asked from the state of
   the outer call, of every accumulator-and-answers that the outer
   call may be given. The handler is rebuilt first, UNDER THE ANSWERS
   OF THE [Let_cont] ITSELF. The text then makes the rewrite of the
   continuation and enters the continuation as not inlinable. The
   body is rebuilt UNDER ANSWERS THAT SAY, OF AN EXIT BY THE
   CONTINUATION WHOSE VALUES THE HANDLER ACCEPTS, THAT THE REBUILT
   BODY LEAVES BY IT WITH THE VALUES THAT A MASK KEEPS (the model's
   [answers_kept_at]; no mask where every parameter is kept). Then
   the [Let_cont] is made. The nest is no record of one run: it says,
   of EVERY values that the calls of a station returned, what holds
   there; it does not say that they returned.
   - Of the term: code is closed in the body.
   - AT THE REBUILDING OF THE HANDLER ([up_kept_handler_asks]): the
     state has [ok], is one that the state of the outer call stays to,
     and holds what is given; the handler's term is covered and its data
     are read there; the accumulator, cleared, is related to the answers
     of the [Let_cont] and has no name; the predicate for the terms
     inside, [acc_ok] and [answers_ok] hold there.
   - AFTER IT, at whatever the handler's [up_post] hands and whatever
     the twenty calls to the decision return: THE HANDLER STAYS
     ([handler_stays_at]: A CONDITION THAT SELECTS A BRANCH).
   - AT THE REBUILDING OF THE BODY ([up_kept_body_asks]): there is a
     mask such that the same holds of the body, and THE ACCUMULATOR
     WITH THE CONTINUATION ENTERED IS RELATED TO THE ANSWERS OF THE
     BODY at that mask.
   - AFTER IT, at whatever the body's [up_post] hands: THE [Let_cont]
     IS MADE ([let_cont_made_at]: A CONDITION THAT SELECTS A BRANCH).
   - AT THE END ([up_kept_end_asks]): the state has [ok], is one that
     the state where the body's [up_post] handed stays to, and holds
     what is handed; the accumulator handed has the upwards
     environment, the creation accumulator and the result of the flow
     analysis of the one given, and [acc_ok]; and five things of the
     [Let_cont] made, said below.

   WHAT THE CLAUSE TAKES AND DOES NOT SHOW. Each is asked of the calls
   of the run from the outer state; none is shown of a run of the
   compiler here:
   - the two conditions that select the branch;
   - EVERY READING OF AN ACCUMULATOR ALONG THE PATH, and that the
     accumulator given to the body's rebuilding, in which the text has
     entered the rewrite and the continuation, is related to the
     answers of the body at the mask ([answers_of] there);
   - FIVE THINGS OF THE [Let_cont] MADE, at the end, for every terms
     that the two rebuildings handed: (1) it reads as the [Let_cont]
     of the continuation, a handler whose parameters are those that
     the mask keeps of the handler's, and the term that the rebuilt
     body read as; (2) the mask fits ([mask_fits]: the parameters
     that it drops are not free in the term of the handler made); (3)
     the metadata of the handler made are those kept
     ([metadata_kept]); (4) THE TERM OF THE HANDLER MADE IS A
     REBUILDING OF THE HANDLER'S TERM under the handler's environment
     and the answers of the [Let_cont]; (5) code is closed in the
     rebuilt body. The handler made is not the one that its
     rebuilding handed back: the text puts lets and phantom bindings
     around it and may mark it cold. (1) and (3) are owed by readings
     of the makers of the text ([Continuation_handler.create],
     [create_non_recursive_let_cont']); (2) by the rewrite, which the
     text makes from the result of the flow analysis; (4) by rules of
     the model for a let put around a handler. NOTHING HERE SHOWS
     THEM: conditions to be discharged;
   - [answers_ok] of the two terms inside; the data of the two terms
     inside at the later states; the names of the accumulators.
   LEFT OUT BY THE FORM OF (1): a rewrite that keeps an extra
   parameter (the parameters of the handler made are then not those
   that a mask keeps of the handler's).

   This file names functions of the Rocq text of Simplify and writes
   out none of them.

   WHICH JOIN AND WHICH MEET are meant in this file: README.md of this
   folder, at those words. *)

From Stdlib Require Import ZArith List.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaValueSpec FlambdaSemanticsSpec FlambdaBindersSpec
  FlambdaUnusedParamsSpec.
From OxCamlFlambda2Types Require Import FlambdaTypingEnv.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.Simplify_expr SimplifyPort.env.Upwards_acc.
From SimplifyPort.decl Require Apply_cont_rewrite_id Bound_parameters
  Continuation Continuation_extra_params_and_args Cost_metrics
  Name_occurrences Rebuilt_expr Simplified_expr Upwards_acc Upwards_env.
From SimplifyPortAgainstModel Require Import FlambdaModelExitsSpec
  FlambdaModelParamsDroppedSpec.
From SimplifyPortAgainstModel Require Import SimplifyExprInductionSpec
  SimplifyLetContRebuildCallsSpec SimplifyLetContKeptRebuildCallsSpec
  SimplifyLetContUpClausesSpec.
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
Local Abbreviation CHt := SimplifyPort.decl.Rebuilt_expr.Continuation_handler.t.
Local Abbreviation asks_up_type :=
  (ocaml_state -> UAt -> Typing_env.t -> SEt -> FlambdaModel.expr -> Prop).

(* ======================================================================== *)
(* 1. The data of a [Let_cont] that is kept                                 *)
(* ======================================================================== *)

(* THE DATA, under the readings [X] of a state, given the data [D_h] of
   the handler's term and [D_b] of the body: as [let_cont_data_of]
   (SimplifyLetContUpClausesSpec.v), but the handler HAS NOT the mark
   "a single inlinable use", and THE BODY'S EXITS BY THE CONTINUATION
   ADMIT THE ENVIRONMENT OF THE HANDLER (the model's [exits_admit], at
   [good] on both sides). *)
Definition let_cont_kept_data_of (X : expr_readings) (good : good_type)
    (D_h D_b : inner_data) (tenv : Typing_env.t) (k : continuation)
    (h : continuation_handler) (body : FlambdaModel.expr) (se : SEt)
    : Prop :=
  exists (rest : SEu.simplified_lets_and_let_conts_)
    (t : SEu.simplified_terminator_)
    (r : SimplifyPort.decl.Removed_operations.t) (c at_unit_toplevel : bool)
    (cont : Kc) (params0 : BPs) (sh : SEt) (is_cold0 : bool)
    (epa0 iepa0 : EPAt) (rewrite_ids : RIDs)
    (original_invariant_params invariant_extra_params : BPs) (se_b : SEt)
    (target : Typing_env.t),
    se_parts X se
    = (SEu.Simplified_let_cont
         (one_kept_handler at_unit_toplevel cont params0 sh is_cold0 epa0
            iepa0 rewrite_ids original_invariant_params
            invariant_extra_params)
         rest,
       t, r, c)
    /\ se_parts X se_b = (rest, t, r, c)
    /\ cont_of X cont = k
    /\ D_b tenv se_b
    /\ D_h target sh
    /\ exits_admit good good tenv body k (handler_params h)
         (handler_metadata_of h) target.

(* ======================================================================== *)
(* 2. The nest of the clause of [asks_up]                                   *)
(* ======================================================================== *)

(* THE ANSWERS UNDER WHICH THE BODY IS REBUILT: those of the
   [Let_cont], but for the exits by its continuation, where the model's
   [answers_kept_at] says that the rebuilt body leaves by it with the
   values that the mask keeps (where the handler accepts the values).
   THE HANDLER'S TERM IS REBUILT UNDER THE ANSWERS OF THE [Let_cont]
   ITSELF. *)
Definition answers_kept_inside (k : continuation) (h : continuation_handler)
    (mask : option (list bool)) (after : answers) : answers :=
  answers_kept_at k (handler_metadata_of h) mask after.

(* AT THE END, at the state [x] where the calls of the end returned the
   [Let_cont] made [re_e] and the accumulator [uacc_e]; the handler's
   rebuilding handed [re_h] and [uacc_h] at the state [v'], the
   body's handed [re_b] and [uacc_e0] at the state [x0]. The state
   has [ok], is one that [x0] stays to, and holds what is handed; the
   accumulator handed has the upwards environment, the creation
   accumulator and the result of the flow analysis of the one given, and
   [acc_ok].
   AND WHAT THE TWO REBUILDINGS HANDED
   MAKES THE [Let_cont] OF THE MODEL'S RULE: for every term that the
   rebuilt handler read as, a rebuilding of the handler's term under
   [target] and the answers of the [Let_cont] with which the
   accumulator had the names, and every term that the rebuilt body
   read as with which the accumulator had the names, [re_e] reads at
   [x] as the [Let_cont] of the continuation, a handler and that
   body, where: the parameters of the handler are those that the mask
   keeps; the mask fits them and the handler's term ([mask_fits]);
   its metadata are those kept ([metadata_kept]); ITS TERM IS A
   REBUILDING OF THE HANDLER'S TERM under [target] and the answers of
   the [Let_cont]; code is closed in the rebuilt body; and the
   accumulator has the names given with those of the [Let_cont]. *)
Definition up_kept_end_asks (St : states) (Xs : ocaml_state -> expr_readings)
    (Us : ocaml_state -> up_readings) (good : good_type)
    (acc_ok : ocaml_state -> UAt -> Prop) (s : ocaml_state) (uacc : UAt)
    (names : list variable) (k_m : continuation) (h_m : continuation_handler)
    (target : Typing_env.t) (after : answers) (mask : option (list bool))
    (v' : ocaml_state) (re_h : REt) (uacc_h : UAt) (x0 : ocaml_state)
    (re_b : REt) (uacc_e0 : UAt) (x : ocaml_state) (re_e : REt)
    (uacc_e : UAt) : Prop :=
  ok St x
  /\ stays St x0 x
  /\ held St x (re_e, uacc_e)
  /\ ue_of (Xs x) uacc_e = ue_of (Xs s) uacc
  /\ SimplifyPort.env.Upwards_acc.creation_dacc (ua_text (Xs x) uacc_e)
     = SimplifyPort.env.Upwards_acc.creation_dacc (ua_text (Xs s) uacc)
  /\ SimplifyPort.env.Upwards_acc.flow_result (ua_text (Xs x) uacc_e)
     = SimplifyPort.env.Upwards_acc.flow_result (ua_text (Xs s) uacc)
  /\ acc_ok x uacc_e
  /\ forall e_h' e_b' : FlambdaModel.expr,
       rebuilt_reads (Xs v') re_h e_h' ->
       rebuilt_under good target after (handler_term h_m) e_h' ->
       uacc_names (Xs v') (Us v') uacc_h
         ([] ++ free_variables_of_expr e_h') ->
       rebuilt_reads (Xs x0) re_b e_b' ->
       uacc_names (Xs x0) (Us x0) uacc_e0
         ([] ++ free_variables_of_expr e_b') ->
       exists (metadata' : handler_metadata) (handler' : FlambdaModel.expr),
         rebuilt_reads (Xs x) re_e
           (Let_cont_non_recursive k_m
              (Handler (keep_all_or mask (handler_params h_m)) metadata'
                 handler')
              e_b')
         /\ mask_fits mask (handler_params h_m) handler'
         /\ metadata_kept mask (handler_metadata_of h_m) metadata'
         /\ rebuilt_under good target after (handler_term h_m) handler'
         /\ code_closed e_b' = true
         /\ uacc_names (Xs x) (Us x) uacc_e
              (names
               ++ free_variables_of_expr
                    (Let_cont_non_recursive k_m
                       (Handler (keep_all_or mask (handler_params h_m))
                          metadata' handler')
                       e_b')).

(* AT THE REBUILDING OF THE BODY, at the state [w] where the calls
   after the handler's rebuilding returned the accumulator [uacc_b2],
   in which the text has entered the continuation as not inlinable.
   THERE IS A MASK (none, where the rewrite keeps every parameter)
   such that: the state has [ok], is one that the state [v'] where the
   handler's rebuilding handed back stays to, and holds what is given;
   the body is covered and its data are read there; THE ACCUMULATOR IS
   RELATED TO THE ANSWERS OF THE BODY ([answers_kept_inside] at the
   mask), has [acc_ok] and no name; [answers_ok] and the predicate
   for the terms inside hold of the body; and at whatever the body's
   [up_post] hands, at every fuel: THE [Let_cont] IS MADE (a
   condition that selects a branch: [let_cont_made_at]), and
   [up_kept_end_asks] of what the calls of the end return. *)
Definition up_kept_body_asks (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings)
    (Ss : ocaml_state -> switch_readings) (Wks : ocaml_state -> in_work)
    (Us : ocaml_state -> up_readings) (good : good_type)
    (covered : FlambdaModel.expr -> Prop) (answers_of : answers_of_type)
    (answers_ok : FlambdaModel.expr -> answers -> Prop)
    (acc_ok : ocaml_state -> UAt -> Prop) (A : asks_up_type)
    (s : ocaml_state) (uacc : UAt) (tenv : Typing_env.t)
    (names : list variable) (k_m : continuation) (h_m : continuation_handler)
    (body_m : FlambdaModel.expr) (target : Typing_env.t) (after : answers)
    (cont : Kc) (no1 : NOt) (cm1 : CMt) (ue1 : UEt) (se_b : SEt)
    (v' : ocaml_state) (re_h : REt) (uacc_h : UAt) (ch : CHt)
    (free_names2 : NOt) (cost : CMt) (w : ocaml_state) (uacc_b2 : UAt)
    : Prop :=
  exists mask : option (list bool),
    ok St w
    /\ stays St v' w
    /\ held St w (se_b, uacc_b2)
    /\ covered body_m
    /\ term_data (Rs w) (Xs w) (Ss w) (Wks w) good body_m tenv se_b
    /\ A w uacc_b2 tenv se_b body_m
    /\ acc_ok w uacc_b2
    /\ answers_of w uacc_b2 tenv (answers_kept_inside k_m h_m mask after)
    /\ answers_ok body_m (answers_kept_inside k_m h_m mask after)
    /\ uacc_names (Xs w) (Us w) uacc_b2 []
    /\ forall (x0 : ocaml_state) (re_b : REt) (uacc_e0 : UAt) (p : nat),
         ok St x0 ->
         stays St w x0 ->
         up_post St Xs Us good acc_ok
           (inside_world tenv (answers_kept_inside k_m h_m mask after)
              body_m)
           w se_b uacc_b2 x0 re_b uacc_e0 ->
         let_cont_made_at cont re_b uacc_e0 p x0
         /\ forall (x : ocaml_state) (re_e : REt) (uacc_e : UAt),
              kept_end_station cont ch free_names2 cost no1 cm1 ue1 re_b
                uacc_e0 p x0 x re_e uacc_e ->
              up_kept_end_asks St Xs Us good acc_ok s uacc names k_m h_m
                target after mask v' re_h uacc_h x0 re_b uacc_e0 x re_e
                uacc_e.

(* AT THE REBUILDING OF THE HANDLER, at the state [v] where the first
   calls returned the cleared accumulator [uacc2]: the state has [ok],
   is one that the state of the outer call stays to, and holds what is given;
   the handler's term is covered and its data are read there under
   [target]; THE ACCUMULATOR IS RELATED TO THE ANSWERS OF THE
   [Let_cont], has [acc_ok] and no name; [answers_ok] and the
   predicate for the terms inside hold of the handler's term; and at
   whatever the handler's [up_post] hands, at every fuel and every
   values that the twenty calls to the decision return: THE HANDLER
   STAYS (a condition that selects a branch: [handler_stays_at]), and
   [up_kept_body_asks] of what the calls to the body's rebuilding
   return. *)
Definition up_kept_handler_asks (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings)
    (Ss : ocaml_state -> switch_readings) (Wks : ocaml_state -> in_work)
    (Us : ocaml_state -> up_readings) (good : good_type)
    (covered : FlambdaModel.expr -> Prop) (answers_of : answers_of_type)
    (answers_ok : FlambdaModel.expr -> answers -> Prop)
    (acc_ok : ocaml_state -> UAt -> Prop) (A : asks_up_type)
    (s : ocaml_state) (uacc : UAt) (tenv : Typing_env.t)
    (names : list variable) (k_m : continuation) (h_m : continuation_handler)
    (body_m : FlambdaModel.expr) (after : answers) (cont : Kc)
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
  /\ answers_of v uacc2 target after
  /\ answers_ok (handler_term h_m) after
  /\ uacc_names (Xs v) (Us v) uacc2 []
  /\ forall (v' : ocaml_state) (re_h : REt) (uacc_h : UAt) (m : nat)
       (rewrite : ACRu.t) (used : BPs) (handler3 : REt) (is_cold : bool)
       (cost : CMt) (ch : CHt) (free_names2 : NOt) (uacc5 : UAt)
       (uenv : UEt) (w20 : ocaml_state),
       ok St v' ->
       stays St v v' ->
       up_post St Xs Us good acc_ok
         (inside_world target after (handler_term h_m)) v sh uacc2 v' re_h
         uacc_h ->
       entry_prefix_station cont at_unit_toplevel rewrite_ids is_cold0
         params epa re_h uacc_h m v' rewrite used handler3 is_cold cost ch
         free_names2 uacc5 uenv w20 ->
       handler_stays_at used handler3 free_names2 uacc5 uenv m w20
       /\ forall (w : ocaml_state) (uacc_b2 : UAt),
            kept_entry_station cont used handler3 is_cold free_names2 uacc5
              uenv m w20 w uacc_b2 ->
            up_kept_body_asks St Rs Xs Ss Wks Us good covered answers_of
              answers_ok acc_ok A s uacc tenv names k_m h_m body_m target
              after cont no1 cm1 ue1 se_b v' re_h uacc_h ch free_names2
              cost w uacc_b2.

(* ======================================================================== *)
(* 3. The clause of [asks_up]                                               *)
(* ======================================================================== *)

(* THE CLAUSE OF [asks_up] AT A [Let_cont] THAT IS NOT RECURSIVE AND IS
   KEPT; [A] is what the terms inside ask. Code is closed in the
   body. And for every parts that the simplified expression reads as
   (one handler without the mark), with the data of the two terms
   inside, an environment of the handler which every exit of the body
   by the continuation admits, every answers and names that the outer
   call may be given with the accumulator, and every fuel:
   [up_kept_handler_asks] of what the first calls return. *)
Definition let_cont_kept_asks_up_clause (St : states)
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
            (one_kept_handler at_unit_toplevel cont params0 sh is_cold0 epa0
               iepa0 rewrite_ids original_invariant_params
               invariant_extra_params)
            rest,
          t, r, c) ->
       se_parts (Xs s) se_b = (rest, t, r, c) ->
       cont_of (Xs s) cont = k_m ->
       term_data (Rs s) (Xs s) (Ss s) (Wks s) good body_m tenv se_b ->
       term_data (Rs s) (Xs s) (Ss s) (Wks s) good (handler_term h_m) target
         sh ->
       exits_admit good good tenv body_m k_m (handler_params h_m)
         (handler_metadata_of h_m) target ->
       answers_of s uacc tenv after ->
       answers_ok (Let_cont_non_recursive k_m h_m body_m) after ->
       acc_ok s uacc ->
       uacc_names (Xs s) (Us s) uacc names ->
       handler_station uacc original_invariant_params params0 epa0 iepa0 n s
         no1 cm1 ue1 params epa v uacc2 ->
       up_kept_handler_asks St Rs Xs Ss Wks Us good covered answers_of
         answers_ok acc_ok A s uacc tenv names k_m h_m body_m after cont
         at_unit_toplevel rewrite_ids is_cold0 no1 cm1 ue1 params epa sh
         se_b target v uacc2.

(* THE CLAUSE GIVES MORE OF A LARGER [A]: [A] occurs in it at the handler and
   at the body only, and only positively, not in an implication antecedent. *)
Definition let_cont_kept_asks_up_monotone_statement : Prop :=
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
      let_cont_kept_asks_up_clause St Rs Xs Ss Wks Us good covered answers_of
        answers_ok acc_ok A s uacc tenv se k_m h_m body_m ->
      let_cont_kept_asks_up_clause St Rs Xs Ss Wks Us good covered answers_of
        answers_ok acc_ok A' s uacc tenv se k_m h_m body_m.
