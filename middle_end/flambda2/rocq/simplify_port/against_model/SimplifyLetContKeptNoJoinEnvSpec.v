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

(* CR mshinwell: the clause [let_cont_kept_no_join_env_asks_clause],
   with [kept_trace_no_join_env_asks] and the two definitions of the
   nest before it ([kept_handler_no_join_env_asks],
   [kept_after_body_no_join_env_asks]), is a nest over the way of
   the text of [simplify_let_cont] (Simplify_let_cont_expr.v): the
   call [Expr.descr], then the three traces of the files
   SimplifyLetContToBodyTraceSpec.v,
   SimplifyLetContToKeptHandlerTraceSpec.v and
   SimplifyLetContToEndTraceSpec.v, taken by name, in the order of
   that text. It writes out no call of that text itself (the calls
   are in the traces, whose files have their own CR). It is a
   predicate of these proofs, and no transcription of that text as a
   function. That file follows
   middle_end/flambda2/simplify/simplify_let_cont_expr.ml (Git blob
   1e6776fc47b1065bac6f7441cda8d138509731a2), a file under the
   compiler's licence (LGPL-2.1 with the special exception on linking,
   the file LICENSE at the root of this repository). The head above
   is the MIT head of this folder. Which notice should this file
   carry: the donor's head, this one, or both with separately scoped
   notices? *)

(* THE WAY DOWN OF A [Let_cont] THAT IS NOT RECURSIVE AND WHOSE HANDLER
   IS KEPT, WHERE NO JOIN IS MADE AND [decisions_keep_env] HOLDS: THE
   CLAUSE WITHOUT THE READING OF THE ACCUMULATOR OF THE CALL ON THE
   HANDLER.
   Definitions and two statements; the proofs are in
   SimplifyLetContKeptNoJoinEnvProofs.v.

   WHY. The clause [let_cont_kept_no_join_asks_clause]
   (SimplifyLetContKeptNoJoinSpec.v) asks, of every environment that
   the answer of the join reads as and that has [handler_made], that
   the accumulator of the call on the handler reads as it. That is
   what [kept_handler_accumulator_reads_statement]
   (SimplifyLetContKeptHandlerReadsSpec.v) shows of a second trace
   on this arm in which the decisions of unboxing answer the
   environment that they were given. So the clause of this file is
   that clause WITHOUT THAT CONDITION AND WITH ONE CONDITION ON THE
   RUN IN ITS PLACE ([decisions_keep_env], at the call on the
   handler, of every second trace): the environment that
   [Unbox_continuation_params.make_decisions] answers is the one
   that it was given. Nothing else of the clause is changed.

   WHICH RUNS THE NEW CONDITION LEAVES OUT: THOSE WHERE THE
   ENVIRONMENT ANSWERED DIFFERS FROM THE ONE GIVEN. By a reading of
   the OCaml text (the head of
   SimplifyLetContKeptHandlerReadsSpec.v) the environment answered
   is the one given where every decision is [Do_not_unbox]; where a
   PART of a parameter is unboxed it defines extra variables, so
   such a run is left out; for a decision [Unbox] with NO part it
   is not determined whether the run is left out. THE CLAUSE
   THAT ASKS THE READING DOES NOT NAME THAT CONDITION: it asks that
   the accumulator reads as an environment that has [handler_made],
   and whether a reading lets the accumulator of a run where the
   environment answered differs read as such an environment is not
   said there.
   SO THIS CLAUSE ASKS ONE CONDITION THAT THAT ONE DOES NOT NAME, and
   it is not shown to hold of every run of which that one holds. A
   run in which a part of a parameter is unboxed is for the clause
   with extra parameters (SimplifyLetContKeptExtraClausesSpec.v),
   and nothing here serves it.

   NOT COVERED, as in the clause that asks the reading: a run in
   which a join is made; a kept exception handler. AND HERE: a run
   where the environment that [make_decisions] answers differs from
   the one given (so a run in which a part of a parameter is
   unboxed).
   [decisions_keep_env]: TESTED, by physical equality of the
   environment answered and the one given, on eight sets of runs:
   it is the value given at every call met with no decision
   [Unbox], and another value, whose contents were not compared, at
   every call met with one. The head of
   SimplifyLetContKeptHandlerReadsSpec.v has the programs, the
   counts and what is not shown.

   WHAT IS STATED.
   1. [let_cont_kept_no_join_env_asks_gives_statement]: the clause
      gives [let_cont_kept_no_join_asks_clause], at the states of
      record.
   2. [let_cont_kept_no_join_env_asks_monotone_statement].

   WHAT THE FIRST STATEMENT TAKES, the premises of
   [kept_handler_accumulator_reads_statement]; the heads of
   SimplifyLetContKeptHandlerReadsSpec.v and of
   SimplifyLetContHandlerReadsSpec.v say each:
   - three laws of the readings;
   - FIVE CLAIMS OF TEXT, ASSUMED: two on the environment
     ([handler_denv_texts]) and three on the accumulator
     ([handler_dacc_texts]); and the landed claims of text of
     [DA.denv] and [DE.typing_env] at the reading of every state;
   - the three assumed keepings of the second trace on this arm;
   - THE TWO CLAIMS ON THE TYPING ENVIRONMENT, ASSUMED AT THE TWO
     CALLS OF EVERY SECOND TRACE ON THIS ARM
     ([kept_handler_env_claims_at]): where the two calls return
     there, the environment answered reads as every environment of
     the model that the one given read as. THEY REQUIRE THIS
     PRESERVATION AT THOSE CALLS; THEY DO NOT SAY IN GENERAL WHAT THE
     READING RETAINS OF THE TWO FIELDS. The head of
     SimplifyLetContHandlerEnvCallsSpec.v says what was read, and
     WHAT WAS TESTED OF THEM: OF ONE READING, WHICH DEPENDS ON NEITHER;
     A READING THAT CARRIES EITHER IS NOT TESTED.

   REACH IS NOT GAINED HERE. What [let_cont_kept_no_join_asks_clause]
   asks beside the condition taken away stays asked, as its head
   says: above all the conditions on the caller of the landed
   statement of [compute_handler_env] where no join is made, with
   the claims of an equation of its premise. WHAT THE LINK IS FOR:
   the reading of the accumulator of the call on the handler is
   derived, under the premises above and the condition on the
   decisions, and asked no longer.

   This file follows no file of the compiler beside what the CR
   above says.

   WHICH JOIN AND WHICH MEET are meant in this file: README.md of this
   folder, at those words. *)

From Stdlib Require Import ZArith List.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaValueSpec FlambdaSemanticsSpec FlambdaAlphaSpec FlambdaNominalSpec
  FlambdaBindersSpec FlambdaSubkindSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaBindingTime FlambdaTypingEnv FlambdaTypingEnvSpec
  FlambdaTypingEnvInvariantSpec FlambdaMeetSpec FlambdaMeetKeepsSpec
  FlambdaJoinEnv FlambdaJoinSpec FlambdaJoinInTermsSpec.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.Simplify_expr SimplifyPort.Simplify_let_cont_expr.
From SimplifyPort.decl Require Apply_cont_rewrite_id Continuation
  Downwards_acc Flambda Num_occurrences Or_unknown Simplified_expr
  Simplify_common.
From SimplifyPortAgainstModel Require Import FlambdaModelJoinOnRunsSpec
  FlambdaModelExitsSpec FlambdaModelJoinExitsSpec.
From SimplifyPortAgainstModel Require Import SimplifyJoinDefineSpec
  SimplifyJoinUseEnvSpec SimplifyJoinHandlerNoJoinSpec
  SimplifyJoinHandlerNoJoinStatesSpec SimplifyJoinHandlerTextSpec.
From SimplifyPortAgainstModel Require Import SimplifyExprStateLawsSpec
  SimplifyExprInductionSpec.
From SimplifyPortAgainstModel Require Import SimplifyReadingsSpec
  SimplifyJoinUseEnvTextsSpec SimplifyValueTextsStatesSpec.
From SimplifyPortAgainstModel Require Import SimplifyLetContToBodyTraceSpec
  SimplifyLetContToHandlerTraceSpec SimplifyLetContToKeptHandlerTraceSpec
  SimplifyLetContToEndTraceSpec SimplifyLetContClausesSpec
  SimplifyLetContRecursiveClausesSpec SimplifyLetContKeptClausesSpec
  SimplifyLetContKeptJoinClausesSpec SimplifyLetContKeptNoJoinSpec
  SimplifyLetContHandlerEnvCallsSpec SimplifyLetContHandlerReadsSpec
  SimplifyLetContKeptHandlerReadsSpec.
(* The names of the states, last. *)
From SimplifyPortAgainstModel Require Import SimplifyStatesSpec
  SimplifyCodesDecl SimplifyReachedSpec SimplifyTextCallsSpec.
Import ListNotations.

Local Abbreviation DAt := SimplifyPort.decl.Downwards_acc.t.
Local Abbreviation SEt := SimplifyPort.decl.Simplified_expr.t.
Local Abbreviation Kc := SimplifyPort.decl.Continuation.t.
Local Abbreviation FlE := SimplifyPort.decl.Flambda.Expr.t.
Local Abbreviation NRHt :=
  SimplifyPort.decl.Flambda.Non_recursive_let_cont_handler.t.
Local Abbreviation OCCt :=
  (SimplifyPort.decl.Or_unknown.t SimplifyPort.decl.Num_occurrences.t).
Local Abbreviation dtu_type :=
  (SimplifyPort.decl.Simplify_common.down_to_up SEt).
Local Abbreviation uses_of_type :=
  (ocaml_state -> DAt -> Kc -> uses_type -> Prop).
Local Abbreviation kept_type :=
  (ocaml_state -> DAt -> ocaml_state -> DAt -> Prop).
Local Abbreviation reads_type :=
  (ocaml_state -> FlE -> FlambdaModel.expr -> Prop).
Local Abbreviation asks_type :=
  (ocaml_state -> DAt -> Typing_env.t -> (Kc -> handler_metadata) -> FlE ->
   FlambdaModel.expr -> Prop).

(* ======================================================================== *)
(* 1. The nest of the clause, without the reading of the accumulator of     *)
(*    the call on the handler                                               *)
(* ======================================================================== *)

(* AT THE CALL ON THE HANDLER, of a second trace [ht] on the arm of a
   handler that is kept, where no join is made:
   [kept_handler_no_join_asks] of SimplifyLetContKeptNoJoinSpec.v
   WITHOUT ITS CONDITION THAT THE ACCUMULATOR OF THE CALL ON THE
   HANDLER READS AS [target], AND WITH THE CONDITION ON THE DECISIONS
   OF UNBOXING ([decisions_keep_env],
   SimplifyLetContKeptHandlerReadsSpec.v): the environment that
   [make_decisions] answers in the trace is the one that it was
   given. *)
Definition kept_handler_no_join_env_asks (St : states)
    (Rs : ocaml_state -> readings) (X : expr_readings)
    (Xs : ocaml_state -> expr_readings) (J : join_readings) {Dv : Type}
    (tv : table_view SimplifyPort.decl.Variable_.t Dv)
    (vr : Dv -> variable -> Prop) (Ss : ocaml_state -> switch_readings)
    (Wks : ocaml_state -> in_work) (good : good_type)
    (uses_of : uses_of_type) (kept : kept_type) (reads : reads_type)
    (A : asks_type) (s : ocaml_state) (dacc : DAt) (tenv : Typing_env.t)
    (metadata_of : Kc -> handler_metadata) (tr : body_trace) (o : lc_opening)
    (s0 : ocaml_state) (dacc0 : DAt) (body'' : FlambdaModel.expr)
    (ht : handler_trace) : Prop :=
  exists (applications : list (Typing_env.t * list simple))
    (metadata_h : Kc -> handler_metadata),
    handler_no_join_asks St Rs X Xs J tv vr tenv tr o (ht_prep ht)
    /\ decisions_keep_env ht
    /\ (forall us : uses_type,
          uses_of s0 dacc0 (th_cont (bt_head tr)) us -> us = applications)
    /\ (forall (application : Typing_env.t * list simple)
          (statics : static_env) (valuation : env),
          In application applications ->
          good (fst application) statics valuation ->
          use_good tenv statics valuation)
    /\ (forall k : Kc, held St s k -> metadata_h k = metadata_of k)
    /\ forall target : Typing_env.t,
         env_reads (Rs (ht_u19 ht))
           (port_de_te Xs (ht_u19 ht) (JPd.handler_env (ht_join ht))) target ->
         handler_made tenv (lo_params o) (lo_kinds o) target ->
         reads (ht_u34 ht) (th_hexpr (bt_head tr)) (lo_handler o)
         /\ (forall k : Kc, uses_of (ht_u34 ht) (ht_dacc_h ht) k [])
         /\ A (ht_u34 ht) (ht_dacc_h ht) target metadata_h
              (th_hexpr (bt_head tr)) (lo_handler o)
         /\ kept_after_handler_asks St Rs Xs Ss Wks good uses_of kept s dacc
              tenv tr o s0 dacc0 body'' ht target metadata_h.

(* AT WHATEVER THE BODY'S [down_post] HANDS ITS CALLBACK:
   [kept_after_body_no_join_asks] of SimplifyLetContKeptNoJoinSpec.v
   with [kept_handler_no_join_env_asks]. *)
Definition kept_after_body_no_join_env_asks (St : states)
    (Rs : ocaml_state -> readings) (X : expr_readings)
    (Xs : ocaml_state -> expr_readings) (J : join_readings) {Dv : Type}
    (tv : table_view SimplifyPort.decl.Variable_.t Dv)
    (vr : Dv -> variable -> Prop) (Ss : ocaml_state -> switch_readings)
    (Wks : ocaml_state -> in_work) (good : good_type)
    (uses_of : uses_of_type) (kept : kept_type) (reads : reads_type)
    (A : asks_type) (s : ocaml_state) (dacc : DAt) (tenv : Typing_env.t)
    (metadata_of : Kc -> handler_metadata) (tr : body_trace) (o : lc_opening)
    : Prop :=
  let n := th_n (bt_head tr) in
  forall (s0 : ocaml_state) (dacc0 : DAt) (se0 : SEt)
    (body'' : FlambdaModel.expr),
    ok St s0 ->
    stays St (bt_t26 tr) s0 ->
    down_post_at St Rs Xs Ss Wks good uses_of kept (body_world tenv o)
      (bt_t26 tr) (bt_dacc_body tr) s0 dacc0 se0 body'' ->
    not_lifting_at n dacc0 s0
    /\ uses_recorded_at tr n dacc0 se0 s0
    /\ sort_normal_at tr n dacc0 se0 s0
    /\ not_single_inlinable_at tr n dacc0 se0 s0
    /\ forall ht : handler_trace,
         head_from (hm_head (hp_mid (ht_prep ht))) n dacc0 se0 s0 ->
         kept_handler_trace_holds St tr ht ->
         handler_end_held St tr ht ->
         kept_handler_no_join_env_asks St Rs X Xs J tv vr Ss Wks good uses_of
           kept reads A s dacc tenv metadata_of tr o s0 dacc0 body'' ht.

(* OF A FIRST TRACE, WHOLE: [kept_trace_no_join_asks] of
   SimplifyLetContKeptNoJoinSpec.v with
   [kept_after_body_no_join_env_asks]. *)
Definition kept_trace_no_join_env_asks (St : states)
    (Rs : ocaml_state -> readings) (X : expr_readings)
    (Xs : ocaml_state -> expr_readings) (J : join_readings) {Dv : Type}
    (tv : table_view SimplifyPort.decl.Variable_.t Dv)
    (vr : Dv -> variable -> Prop) (Ss : ocaml_state -> switch_readings)
    (Wks : ocaml_state -> in_work) (good : good_type)
    (covered : FlambdaModel.expr -> Prop) (uses_of : uses_of_type)
    (kept : kept_type) (reads : reads_type) (A : asks_type) (s : ocaml_state)
    (dacc : DAt) (tenv : Typing_env.t) (metadata_of : Kc -> handler_metadata)
    (e_m : FlambdaModel.expr) (tr : body_trace) : Prop :=
  create_answers_record tr
  /\ create_non_recursive_answers_constructor tr
  /\ th_is_exn (bt_head tr) = false
  /\ exists o : lc_opening,
       body_asks St Rs Xs covered uses_of reads A s tenv metadata_of e_m tr o
       /\ kept_after_body_no_join_env_asks St Rs X Xs J tv vr Ss Wks good
            uses_of kept reads A s dacc tenv metadata_of tr o.

(* ======================================================================== *)
(* 2. The clause of [asks]                                                  *)
(* ======================================================================== *)

(* THE CLAUSE OF [asks] AT A [Let_cont] THAT IS NOT RECURSIVE, WHOSE
   HANDLER IS KEPT AND SIMPLIFIED UNDER AN ENVIRONMENT MADE WITH NO
   JOIN, WHERE [decisions_keep_env] HOLDS, WITHOUT THE READING OF
   THE ACCUMULATOR OF THE CALL ON THE HANDLER:
   [let_cont_kept_no_join_asks_clause] of
   SimplifyLetContKeptNoJoinSpec.v with [kept_trace_no_join_env_asks]
   in the place of [kept_trace_no_join_asks]. *)
Definition let_cont_kept_no_join_env_asks_clause (St : states)
    (Rs : ocaml_state -> readings) (X : expr_readings)
    (Xs : ocaml_state -> expr_readings) (J : join_readings) {Dv : Type}
    (tv : table_view SimplifyPort.decl.Variable_.t Dv)
    (vr : Dv -> variable -> Prop) (Ss : ocaml_state -> switch_readings)
    (Wks : ocaml_state -> in_work) (good : good_type)
    (covered : FlambdaModel.expr -> Prop) (uses_of : uses_of_type)
    (kept : kept_type) (reads : reads_type) (A : asks_type) (s : ocaml_state)
    (dacc : DAt) (tenv : Typing_env.t) (metadata_of : Kc -> handler_metadata)
    (expr : FlE) (k_m : continuation) (h_m : continuation_handler)
    (body_m : FlambdaModel.expr) : Prop :=
  (forall (k : Kc) (us : uses_type),
     held St s k -> uses_of s dacc k us -> us = [])
  /\ later_ok St s expr (SimplifyPort.decl.Flambda.Expr.descr expr)
       (fun _ d s1 =>
          forall (handler : NRHt) (occurrences : OCCt)
            (traps can_be_lifted : bool) (down_to_up : dtu_type) (n : nat),
            d
            = SimplifyPort.decl.Flambda.Let_cont
                (lc_term handler occurrences traps can_be_lifted) ->
            let c := {| en_s := s; en_dacc := dacc; en_dtu := down_to_up |} in
            still_recording_from St c n s1
              (lc_term handler occurrences traps can_be_lifted)
            /\ forall tr : body_trace,
                 th_n (bt_head tr) = n ->
                 th_s1 (bt_head tr) = s1 ->
                 th_let_cont (bt_head tr)
                 = lc_term handler occurrences traps can_be_lifted ->
                 trace_holds St c tr ->
                 trace_end_held St c tr ->
                 kept_trace_no_join_env_asks St Rs X Xs J tv vr Ss Wks good
                   covered uses_of kept reads A s dacc tenv metadata_of
                   (Let_cont_non_recursive k_m h_m body_m) tr).

(* ======================================================================== *)
(* 3. The statements of the clause                                          *)
(* ======================================================================== *)

(* THE CLAUSE GIVES THE CLAUSE THAT ASKS THE READING
   ([let_cont_kept_no_join_asks_clause]), at the states of record:
   under the three laws of the readings, the claims of text, the
   three keepings of the second trace on this arm and the two claims
   on the typing environment at the calls of the traces (the
   premises of [kept_handler_accumulator_reads_statement],
   SimplifyLetContKeptHandlerReadsSpec.v). *)
Definition let_cont_kept_no_join_env_asks_gives_statement : Prop :=
  forall (starts : run_start -> Prop) (Rs : ocaml_state -> readings)
    (X : expr_readings) (Xs : ocaml_state -> expr_readings)
    (J : join_readings) (Dv : Type)
    (tv : table_view SimplifyPort.decl.Variable_.t Dv)
    (vr : Dv -> variable -> Prop) (Ss : ocaml_state -> switch_readings)
    (Wks : ocaml_state -> in_work) (Us : ocaml_state -> up_readings)
    (Ws : ocaml_state -> rewrite_readings) (good : good_type)
    (covered : FlambdaModel.expr -> Prop) (uses_of : uses_of_type)
    (kept : kept_type) (reads : reads_type) (A : asks_type),
    let St := record_states starts in
    expr_state_laws St Xs Us Ws ->
    type_env_follow St Rs ->
    reading_held St (port_de_te Xs) ->
    handler_denv_texts Xs ->
    handler_dacc_texts Xs ->
    (forall s : ocaml_state, value_text_claims (Xs s)) ->
    enter_flow_keeps St ->
    lifting_fold_keeps St ->
    lifting_types_keep St ->
    kept_handler_env_claims_at St Rs Xs ->
    forall (s : ocaml_state) (dacc : DAt) (tenv : Typing_env.t)
      (metadata_of : Kc -> handler_metadata) (expr : FlE)
      (k_m : continuation) (h_m : continuation_handler)
      (body_m : FlambdaModel.expr),
      let_cont_kept_no_join_env_asks_clause St Rs X Xs J tv vr Ss Wks good
        covered uses_of kept reads A s dacc tenv metadata_of expr k_m h_m
        body_m ->
      let_cont_kept_no_join_asks_clause St Rs X Xs J tv vr Ss Wks good
        covered uses_of kept reads A s dacc tenv metadata_of expr k_m h_m
        body_m.

(* THE CLAUSE GIVES MORE OF A LARGER [A]. *)
Definition let_cont_kept_no_join_env_asks_monotone_statement : Prop :=
  forall (St : states) (Rs : ocaml_state -> readings) (X : expr_readings)
    (Xs : ocaml_state -> expr_readings) (J : join_readings) (Dv : Type)
    (tv : table_view SimplifyPort.decl.Variable_.t Dv)
    (vr : Dv -> variable -> Prop) (Ss : ocaml_state -> switch_readings)
    (Wks : ocaml_state -> in_work) (good : good_type)
    (covered : FlambdaModel.expr -> Prop) (uses_of : uses_of_type)
    (kept : kept_type) (reads : reads_type) (A A' : asks_type),
    (forall (s : ocaml_state) (dacc : DAt) (tenv : Typing_env.t)
       (metadata_of : Kc -> handler_metadata) (expr : FlE)
       (e_m : FlambdaModel.expr),
       A s dacc tenv metadata_of expr e_m ->
       A' s dacc tenv metadata_of expr e_m) ->
    forall (s : ocaml_state) (dacc : DAt) (tenv : Typing_env.t)
      (metadata_of : Kc -> handler_metadata) (expr : FlE)
      (k_m : continuation) (h_m : continuation_handler)
      (body_m : FlambdaModel.expr),
      let_cont_kept_no_join_env_asks_clause St Rs X Xs J tv vr Ss Wks good
        covered uses_of kept reads A s dacc tenv metadata_of expr k_m h_m
        body_m ->
      let_cont_kept_no_join_env_asks_clause St Rs X Xs J tv vr Ss Wks good
        covered uses_of kept reads A' s dacc tenv metadata_of expr k_m h_m
        body_m.
