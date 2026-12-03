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

(* CR mshinwell: the clause [let_cont_one_use_env_asks_clause], with
   [trace_one_use_env_asks] and the two definitions of the nest
   before it ([handler_of_one_use_env_asks],
   [after_body_one_use_env_asks]), is a nest over the way of the
   text of [simplify_let_cont] (Simplify_let_cont_expr.v): the call
   [Expr.descr], then the three traces of the files
   SimplifyLetContToBodyTraceSpec.v,
   SimplifyLetContToHandlerTraceSpec.v and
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
   IS SIMPLIFIED UNDER THE ENVIRONMENT OF ITS ONE INLINABLE USE: THE
   CLAUSE WITHOUT THE READING OF THE ACCUMULATOR OF THE CALL ON THE
   HANDLER. Definitions and two statements; the proofs are in
   SimplifyLetContHandlerOneUseEnvProofs.v.

   WHY. The clause [let_cont_one_use_asks_clause]
   (SimplifyLetContHandlerOneUseSpec.v) asks, of every environment
   that the answer of the join reads as and that has [use_made],
   that the accumulator of the call on the handler reads as it. That
   is what [handler_accumulator_reads_statement]
   (SimplifyLetContHandlerReadsSpec.v) shows of a second trace. So
   the clause of this file is that clause WITHOUT THAT CONDITION,
   and nothing else of it is changed.

   WHAT IS STATED.
   1. [let_cont_one_use_env_asks_gives_statement]: the clause gives
      [let_cont_one_use_asks_clause], at the states of record.
   2. [let_cont_one_use_env_asks_monotone_statement].

   WHAT THE FIRST STATEMENT TAKES, the premises of
   [handler_accumulator_reads_statement]; the head of
   SimplifyLetContHandlerReadsSpec.v says each:
   - three laws of the readings;
   - FIVE CLAIMS OF TEXT, ASSUMED: two on the environment
     ([handler_denv_texts]) and three on the accumulator
     ([handler_dacc_texts]); and the landed claims of text of
     [DA.denv] and [DE.typing_env] at the reading of every state;
   - the two assumed keepings of the second trace;
   - THE TWO CLAIMS ON THE TYPING ENVIRONMENT, ASSUMED AT THE TWO
     CALLS OF EVERY SECOND TRACE ([handler_env_claims_at]): where
     [T.Typing_env.with_code_age_relation] and
     [T.Typing_env.bump_current_level_scope] return there, the
     environment answered reads as every environment of the model
     that the one given read as. THEY REQUIRE THIS PRESERVATION AT
     THOSE CALLS; THEY DO NOT SAY IN GENERAL WHAT THE READING
     RETAINS OF THE TWO FIELDS. The head of
     SimplifyLetContHandlerEnvCallsSpec.v says what was read, and
     WHAT WAS TESTED OF THEM: OF ONE READING, WHICH DEPENDS ON NEITHER;
     A READING THAT CARRIES EITHER IS NOT TESTED.

   REACH IS NOT GAINED HERE. What [let_cont_one_use_asks_clause]
   asks beside the condition taken away stays asked, as its head
   says: above all the packaged premise of the environment of a
   use, whole, of which that head says that parts are recorded as
   false of the compiler in the landed form. WHAT THE LINK IS FOR:
   the reading of the accumulator of the call on the handler is
   derived, under the premises above, and asked no longer.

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
  FlambdaTypingEnvInvariantSpec FlambdaMeetSpec FlambdaMeetKeepsSpec.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.Simplify_expr SimplifyPort.Simplify_let_cont_expr.
From SimplifyPort.decl Require Continuation Downwards_acc Flambda
  Num_occurrences One_continuation_use Or_unknown Simplified_expr
  Simplify_common.
From SimplifyPortAgainstModel Require Import SimplifyJoinUseEnvSpec
  SimplifyJoinHandlerOneUseStatesSpec SimplifyJoinHandlerOneUseMadeStatesSpec
  SimplifyJoinHandlerTextSpec.
From SimplifyPortAgainstModel Require Import SimplifyExprStateLawsSpec
  SimplifyExprInductionSpec.
From SimplifyPortAgainstModel Require Import SimplifyReadingsSpec
  SimplifyJoinUseEnvTextsSpec SimplifyValueTextsStatesSpec.
From SimplifyPortAgainstModel Require Import SimplifyLetContToBodyTraceSpec
  SimplifyLetContToHandlerTraceSpec SimplifyLetContToEndTraceSpec
  SimplifyLetContClausesSpec SimplifyLetContHandlerOneUseSpec
  SimplifyLetContHandlerEnvCallsSpec SimplifyLetContHandlerStatesSpec
  SimplifyLetContHandlerReadsSpec.
(* The names of the states, last. *)
From SimplifyPortAgainstModel Require Import SimplifyStatesSpec
  SimplifyCodesDecl SimplifyReachedSpec SimplifyTextCallsSpec.
Import ListNotations.

Local Abbreviation DAt := SimplifyPort.decl.Downwards_acc.t.
Local Abbreviation SEt := SimplifyPort.decl.Simplified_expr.t.
Local Abbreviation Kc := SimplifyPort.decl.Continuation.t.
Local Abbreviation FlE := SimplifyPort.decl.Flambda.Expr.t.
Local Abbreviation Ut := SimplifyPort.decl.One_continuation_use.t.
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

(* AT THE CALL ON THE HANDLER, of a second trace [ht]:
   [handler_of_one_use_asks] of SimplifyLetContHandlerOneUseSpec.v
   WITHOUT ITS CONDITION THAT THE ACCUMULATOR OF THE CALL ON THE
   HANDLER READS AS [target]. *)
Definition handler_of_one_use_env_asks (St : states)
    (Rs : ocaml_state -> readings) (X : expr_readings)
    (Xs : ocaml_state -> expr_readings) (J : join_readings) {Dv Dn : Type}
    (tv : table_view SimplifyPort.decl.Variable_.t Dv)
    (vr : Dv -> variable -> Prop)
    (tnm : table_view SimplifyPort.decl.Name.t Dn) (nmr : Dn -> name -> Prop)
    (Vs : ocaml_state -> SimplifyPort.decl.Variable_.t -> variable)
    (Ss : ocaml_state -> switch_readings) (Wks : ocaml_state -> in_work)
    (good : good_type) (uses_of : uses_of_type) (kept : kept_type)
    (reads : reads_type) (A : asks_type) (s : ocaml_state) (dacc : DAt)
    (tenv : Typing_env.t) (metadata_of : Kc -> handler_metadata)
    (tr : body_trace) (o : lc_opening) (s0 : ocaml_state) (dacc0 : DAt)
    (se0 : SEt) (ht : handler_trace) : Prop :=
  exists (use : Ut) (tenv_use : Typing_env.t) (args : list simple)
    (metadata_h : Kc -> handler_metadata),
    handler_one_use_asks St Rs X Xs J tv vr tnm nmr Vs tr o (ht_prep ht) use
      tenv_use args
    /\ (forall us : uses_type,
          uses_of s0 dacc0 (th_cont (bt_head tr)) us ->
          us = [(tenv_use, args)])
    /\ Forall
         (fun x => Typing_env.mem None tenv_use (Name_var x) = false)
         (lo_params o)
    /\ (forall k : Kc, held St s k -> metadata_h k = metadata_of k)
    /\ forall target : Typing_env.t,
         env_reads (Rs (ht_u19 ht))
           (port_de_te Xs (ht_u19 ht) (JPd.handler_env (ht_join ht))) target ->
         use_made good tenv_use (lo_params o) (lo_kinds o) args target ->
         reads (ht_u34 ht) (th_hexpr (bt_head tr)) (lo_handler o)
         /\ (forall k : Kc, uses_of (ht_u34 ht) (ht_dacc_h ht) k [])
         /\ A (ht_u34 ht) (ht_dacc_h ht) target metadata_h
              (th_hexpr (bt_head tr)) (lo_handler o)
         /\ after_handler_asks St Rs Xs Ss Wks good uses_of kept s dacc tenv
              tr o s0 dacc0 se0 ht target metadata_h.

(* AT WHATEVER THE BODY'S [down_post] HANDS ITS CALLBACK:
   [after_body_asks] with [handler_of_one_use_env_asks]. *)
Definition after_body_one_use_env_asks (St : states)
    (Rs : ocaml_state -> readings) (X : expr_readings)
    (Xs : ocaml_state -> expr_readings) (J : join_readings) {Dv Dn : Type}
    (tv : table_view SimplifyPort.decl.Variable_.t Dv)
    (vr : Dv -> variable -> Prop)
    (tnm : table_view SimplifyPort.decl.Name.t Dn) (nmr : Dn -> name -> Prop)
    (Vs : ocaml_state -> SimplifyPort.decl.Variable_.t -> variable)
    (Ss : ocaml_state -> switch_readings) (Wks : ocaml_state -> in_work)
    (good : good_type) (uses_of : uses_of_type) (kept : kept_type)
    (reads : reads_type) (A : asks_type) (s : ocaml_state) (dacc : DAt)
    (tenv : Typing_env.t) (metadata_of : Kc -> handler_metadata)
    (tr : body_trace) (o : lc_opening) : Prop :=
  let n := th_n (bt_head tr) in
  forall (s0 : ocaml_state) (dacc0 : DAt) (se0 : SEt),
    ok St s0 ->
    stays St (bt_t26 tr) s0 ->
    down_post St Rs Xs Ss Wks good uses_of kept (body_world tenv o)
      (bt_t26 tr) (bt_dacc_body tr) (th_body (bt_head tr)) s0 dacc0 se0 ->
    not_lifting_at n dacc0 s0
    /\ uses_recorded_at tr n dacc0 se0 s0
    /\ sort_normal_at tr n dacc0 se0 s0
    /\ single_inlinable_at tr n dacc0 se0 s0
    /\ forall ht : handler_trace,
         head_from (hm_head (hp_mid (ht_prep ht))) n dacc0 se0 s0 ->
         handler_trace_holds St tr ht ->
         handler_end_held St tr ht ->
         handler_of_one_use_env_asks St Rs X Xs J tv vr tnm nmr Vs Ss Wks good
           uses_of kept reads A s dacc tenv metadata_of tr o s0 dacc0 se0 ht.

(* OF A FIRST TRACE, WHOLE: [trace_asks] with
   [after_body_one_use_env_asks]. *)
Definition trace_one_use_env_asks (St : states) (Rs : ocaml_state -> readings)
    (X : expr_readings) (Xs : ocaml_state -> expr_readings)
    (J : join_readings) {Dv Dn : Type}
    (tv : table_view SimplifyPort.decl.Variable_.t Dv)
    (vr : Dv -> variable -> Prop)
    (tnm : table_view SimplifyPort.decl.Name.t Dn) (nmr : Dn -> name -> Prop)
    (Vs : ocaml_state -> SimplifyPort.decl.Variable_.t -> variable)
    (Ss : ocaml_state -> switch_readings) (Wks : ocaml_state -> in_work)
    (good : good_type) (covered : FlambdaModel.expr -> Prop)
    (uses_of : uses_of_type) (kept : kept_type) (reads : reads_type)
    (A : asks_type) (s : ocaml_state) (dacc : DAt) (tenv : Typing_env.t)
    (metadata_of : Kc -> handler_metadata) (e_m : FlambdaModel.expr)
    (tr : body_trace) : Prop :=
  create_answers_record tr
  /\ create_non_recursive_answers_constructor tr
  /\ exists o : lc_opening,
       body_asks St Rs Xs covered uses_of reads A s tenv metadata_of e_m tr o
       /\ after_body_one_use_env_asks St Rs X Xs J tv vr tnm nmr Vs Ss Wks good
            uses_of kept reads A s dacc tenv metadata_of tr o.

(* ======================================================================== *)
(* 2. The clause of [asks]                                                  *)
(* ======================================================================== *)

(* THE CLAUSE OF [asks] AT A [Let_cont] THAT IS NOT RECURSIVE AND WHOSE
   HANDLER IS SIMPLIFIED UNDER THE ENVIRONMENT OF ITS ONE INLINABLE
   USE, WITHOUT THE READING OF THE ACCUMULATOR OF THE CALL ON THE
   HANDLER: [let_cont_one_use_asks_clause] of
   SimplifyLetContHandlerOneUseSpec.v with [trace_one_use_env_asks]
   in the place of [trace_one_use_asks]. *)
Definition let_cont_one_use_env_asks_clause (St : states)
    (Rs : ocaml_state -> readings) (X : expr_readings)
    (Xs : ocaml_state -> expr_readings) (J : join_readings) {Dv Dn : Type}
    (tv : table_view SimplifyPort.decl.Variable_.t Dv)
    (vr : Dv -> variable -> Prop)
    (tnm : table_view SimplifyPort.decl.Name.t Dn) (nmr : Dn -> name -> Prop)
    (Vs : ocaml_state -> SimplifyPort.decl.Variable_.t -> variable)
    (Ss : ocaml_state -> switch_readings) (Wks : ocaml_state -> in_work)
    (good : good_type) (covered : FlambdaModel.expr -> Prop)
    (uses_of : uses_of_type) (kept : kept_type) (reads : reads_type)
    (A : asks_type) (s : ocaml_state) (dacc : DAt) (tenv : Typing_env.t)
    (metadata_of : Kc -> handler_metadata) (expr : FlE) (k_m : continuation)
    (h_m : continuation_handler) (body_m : FlambdaModel.expr) : Prop :=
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
                 trace_one_use_env_asks St Rs X Xs J tv vr tnm nmr Vs Ss Wks
                   good covered uses_of kept reads A s dacc tenv metadata_of
                   (Let_cont_non_recursive k_m h_m body_m) tr).

(* ======================================================================== *)
(* 3. The statements of the clause                                          *)
(* ======================================================================== *)

(* THE CLAUSE GIVES THE CLAUSE THAT ASKS THE READING
   ([let_cont_one_use_asks_clause]), at the states of record: under
   the three laws of the readings, the claims of text, the two
   keepings of the second trace and the two claims on the typing
   environment at the calls of the traces (the premises of
   [handler_accumulator_reads_statement],
   SimplifyLetContHandlerReadsSpec.v). *)
Definition let_cont_one_use_env_asks_gives_statement : Prop :=
  forall (starts : run_start -> Prop) (Rs : ocaml_state -> readings)
    (X : expr_readings) (Xs : ocaml_state -> expr_readings)
    (J : join_readings) (Dv Dn : Type)
    (tv : table_view SimplifyPort.decl.Variable_.t Dv)
    (vr : Dv -> variable -> Prop)
    (tnm : table_view SimplifyPort.decl.Name.t Dn) (nmr : Dn -> name -> Prop)
    (Vs : ocaml_state -> SimplifyPort.decl.Variable_.t -> variable)
    (Ss : ocaml_state -> switch_readings) (Wks : ocaml_state -> in_work)
    (Us : ocaml_state -> up_readings) (Ws : ocaml_state -> rewrite_readings)
    (good : good_type) (covered : FlambdaModel.expr -> Prop)
    (uses_of : uses_of_type) (kept : kept_type) (reads : reads_type)
    (A : asks_type),
    let St := record_states starts in
    expr_state_laws St Xs Us Ws ->
    type_env_follow St Rs ->
    reading_held St (port_de_te Xs) ->
    handler_denv_texts Xs ->
    handler_dacc_texts Xs ->
    (forall s : ocaml_state, value_text_claims (Xs s)) ->
    enter_flow_keeps St ->
    lifting_fold_keeps St ->
    handler_env_claims_at St Rs Xs ->
    forall (s : ocaml_state) (dacc : DAt) (tenv : Typing_env.t)
      (metadata_of : Kc -> handler_metadata) (expr : FlE)
      (k_m : continuation) (h_m : continuation_handler)
      (body_m : FlambdaModel.expr),
      let_cont_one_use_env_asks_clause St Rs X Xs J tv vr tnm nmr Vs Ss Wks
        good covered uses_of kept reads A s dacc tenv metadata_of expr k_m
        h_m body_m ->
      let_cont_one_use_asks_clause St Rs X Xs J tv vr tnm nmr Vs Ss Wks good
        covered uses_of kept reads A s dacc tenv metadata_of expr k_m h_m
        body_m.

(* THE CLAUSE GIVES MORE OF A LARGER [A]. *)
Definition let_cont_one_use_env_asks_monotone_statement : Prop :=
  forall (St : states) (Rs : ocaml_state -> readings) (X : expr_readings)
    (Xs : ocaml_state -> expr_readings) (J : join_readings) (Dv Dn : Type)
    (tv : table_view SimplifyPort.decl.Variable_.t Dv)
    (vr : Dv -> variable -> Prop)
    (tnm : table_view SimplifyPort.decl.Name.t Dn) (nmr : Dn -> name -> Prop)
    (Vs : ocaml_state -> SimplifyPort.decl.Variable_.t -> variable)
    (Ss : ocaml_state -> switch_readings) (Wks : ocaml_state -> in_work)
    (good : good_type) (covered : FlambdaModel.expr -> Prop)
    (uses_of : uses_of_type) (kept : kept_type) (reads : reads_type)
    (A A' : asks_type),
    (forall (s : ocaml_state) (dacc : DAt) (tenv : Typing_env.t)
       (metadata_of : Kc -> handler_metadata) (expr : FlE)
       (e_m : FlambdaModel.expr),
       A s dacc tenv metadata_of expr e_m ->
       A' s dacc tenv metadata_of expr e_m) ->
    forall (s : ocaml_state) (dacc : DAt) (tenv : Typing_env.t)
      (metadata_of : Kc -> handler_metadata) (expr : FlE)
      (k_m : continuation) (h_m : continuation_handler)
      (body_m : FlambdaModel.expr),
      let_cont_one_use_env_asks_clause St Rs X Xs J tv vr tnm nmr Vs Ss Wks
        good covered uses_of kept reads A s dacc tenv metadata_of expr k_m
        h_m body_m ->
      let_cont_one_use_env_asks_clause St Rs X Xs J tv vr tnm nmr Vs Ss Wks
        good covered uses_of kept reads A' s dacc tenv metadata_of expr k_m
        h_m body_m.

