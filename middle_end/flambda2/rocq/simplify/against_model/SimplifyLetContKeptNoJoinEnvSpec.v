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

(* This file defines [let_cont_kept_no_join_env_asks_clause], a clause of
   [asks] in the induction over a term (SimplifyExprInductionSpec.v) for a
   [Let_cont] that is not recursive and whose handler is kept and simplified
   under an environment made with no join. README.md explains the terms
   reading, accumulator, model and Rocq text of Simplify, and which join and
   which meet this file means.

   The clause is [let_cont_kept_no_join_asks_clause]
   (SimplifyLetContKeptNoJoinSpec.v) with one change at the call on the
   handler. If the typing environment of the downward environment in the
   result of [Join_points.compute_handler_env] has a reading [target] that
   satisfies [handler_made], which describes the environment made for the
   handler from the one at the fork, that clause asks that the accumulator
   of the call on the handler has [target] as a reading. This clause asks
   instead [decisions_keep_env] (SimplifyLetContKeptHandlerReadsSpec.v):
   that [make_decisions] answers the environment that it was given. A run
   in which a part of a parameter is unboxed is for the clause with extra
   parameters (SimplifyLetContKeptExtraClausesSpec.v).

   The proofs are in SimplifyLetContKeptNoJoinEnvProofs.v.
   1. [let_cont_kept_no_join_env_asks_gives_statement]: at the states of
      record, the clause implies [let_cont_kept_no_join_asks_clause], under
      premises that [kept_handler_accumulator_reads_statement] also takes.
   2. [let_cont_kept_no_join_env_asks_monotone_statement]: the clause is
      monotone in [A], what the terms inside ask. *)

From Stdlib Require Import ZArith List.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaValueSpec FlambdaSemanticsSpec FlambdaAlphaSpec FlambdaNominalSpec
  FlambdaBindersSpec FlambdaSubkindSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaBindingTime FlambdaTypingEnv FlambdaTypingEnvSpec
  FlambdaTypingEnvInvariantSpec FlambdaMeetSpec FlambdaMeetKeepsSpec
  FlambdaJoinEnv FlambdaJoinSpec FlambdaJoinInTermsSpec.
From Simplify Require Import Port_monad Kit_laws.
Require Simplify.Simplify_expr Simplify.Simplify_let_cont_expr.
From Simplify.decl Require Apply_cont_rewrite_id Continuation
  Downwards_acc Flambda Num_occurrences Or_unknown Simplified_expr
  Simplify_common.
From SimplifyAgainstModel Require Import FlambdaModelJoinOnRunsSpec
  FlambdaModelExitsSpec FlambdaModelJoinExitsSpec.
From SimplifyAgainstModel Require Import SimplifyJoinDefineSpec
  SimplifyJoinUseEnvSpec SimplifyJoinHandlerNoJoinSpec
  SimplifyJoinHandlerNoJoinStatesSpec SimplifyJoinHandlerTextSpec.
From SimplifyAgainstModel Require Import SimplifyExprStateLawsSpec
  SimplifyExprInductionSpec.
From SimplifyAgainstModel Require Import SimplifyReadingsSpec
  SimplifyJoinUseEnvTextsSpec SimplifyValueTextsStatesSpec.
From SimplifyAgainstModel Require Import SimplifyLetContToBodyTraceSpec
  SimplifyLetContToHandlerTraceSpec SimplifyLetContToKeptHandlerTraceSpec
  SimplifyLetContToEndTraceSpec SimplifyLetContClausesSpec
  SimplifyLetContRecursiveClausesSpec SimplifyLetContKeptClausesSpec
  SimplifyLetContKeptJoinClausesSpec SimplifyLetContKeptNoJoinSpec
  SimplifyLetContHandlerEnvCallsSpec SimplifyLetContHandlerReadsSpec
  SimplifyLetContKeptHandlerReadsSpec.
(* The modules that name the states come last. *)
From SimplifyAgainstModel Require Import SimplifyStatesSpec
  SimplifyCodesDecl SimplifyReachedSpec SimplifyTextCallsSpec.
Import ListNotations.

Local Abbreviation DAt := Simplify.decl.Downwards_acc.t.
Local Abbreviation SEt := Simplify.decl.Simplified_expr.t.
Local Abbreviation Kc := Simplify.decl.Continuation.t.
Local Abbreviation FlE := Simplify.decl.Flambda.Expr.t.
Local Abbreviation NRHt :=
  Simplify.decl.Flambda.Non_recursive_let_cont_handler.t.
Local Abbreviation OCCt :=
  (Simplify.decl.Or_unknown.t Simplify.decl.Num_occurrences.t).
Local Abbreviation dtu_type :=
  (Simplify.decl.Simplify_common.down_to_up SEt).
Local Abbreviation uses_of_type :=
  (ocaml_state -> DAt -> Kc -> uses_type -> Prop).
Local Abbreviation kept_type :=
  (ocaml_state -> DAt -> ocaml_state -> DAt -> Prop).
Local Abbreviation reads_type :=
  (ocaml_state -> FlE -> FlambdaTermLanguage.expr -> Prop).
Local Abbreviation asks_type :=
  (ocaml_state -> DAt -> Typing_env.t -> (Kc -> handler_metadata) -> FlE ->
   FlambdaTermLanguage.expr -> Prop).

(* ======================================================================== *)
(* 1. The nest of the clause, without the condition on the accumulator      *)
(*    of the call on the handler                                            *)
(* ======================================================================== *)

(* At the call on the handler of the handler trace [ht], this is
   [kept_handler_no_join_asks] (SimplifyLetContKeptNoJoinSpec.v) with
   [decisions_keep_env ht] in place of the condition on the accumulator. *)
Definition kept_handler_no_join_env_asks (St : states)
    (Rs : ocaml_state -> readings) (X : expr_readings)
    (Xs : ocaml_state -> expr_readings) (J : join_readings) {Dv : Type}
    (tv : table_view Simplify.decl.Variable_.t Dv)
    (vr : Dv -> variable -> Prop) (Ss : ocaml_state -> switch_readings)
    (Wks : ocaml_state -> in_work) (good : good_type)
    (uses_of : uses_of_type) (kept : kept_type) (reads : reads_type)
    (A : asks_type) (s : ocaml_state) (dacc : DAt) (tenv : Typing_env.t)
    (metadata_of : Kc -> handler_metadata) (tr : body_trace) (o : lc_opening)
    (s0 : ocaml_state) (dacc0 : DAt) (body'' : FlambdaTermLanguage.expr)
    (ht : handler_trace) : Prop :=
  exists (applications : list (Typing_env.t * list simple))
    (metadata_h : Kc -> handler_metadata),
    handler_no_join_asks St Rs X Xs J tv vr tenv tr o (ht_prep ht)
    (* CR-someday mshinwell: this condition leaves out the runs in which
       [make_decisions] answers another environment than the one it was
       given, for example where a part of a parameter is unboxed.
       [let_cont_kept_no_join_env_asks_monotone_statement] concludes with
       the clause that holds this condition. *)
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

(* At each result that the body's [down_post] hands to its callback, this is
   [kept_after_body_no_join_asks] (SimplifyLetContKeptNoJoinSpec.v) with
   [kept_handler_no_join_env_asks] in place of [kept_handler_no_join_asks]. *)
Definition kept_after_body_no_join_env_asks (St : states)
    (Rs : ocaml_state -> readings) (X : expr_readings)
    (Xs : ocaml_state -> expr_readings) (J : join_readings) {Dv : Type}
    (tv : table_view Simplify.decl.Variable_.t Dv)
    (vr : Dv -> variable -> Prop) (Ss : ocaml_state -> switch_readings)
    (Wks : ocaml_state -> in_work) (good : good_type)
    (uses_of : uses_of_type) (kept : kept_type) (reads : reads_type)
    (A : asks_type) (s : ocaml_state) (dacc : DAt) (tenv : Typing_env.t)
    (metadata_of : Kc -> handler_metadata) (tr : body_trace) (o : lc_opening)
    : Prop :=
  let n := th_n (bt_head tr) in
  forall (s0 : ocaml_state) (dacc0 : DAt) (se0 : SEt)
    (body'' : FlambdaTermLanguage.expr),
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

(* Of the whole body trace [tr], this is [kept_trace_no_join_asks]
   (SimplifyLetContKeptNoJoinSpec.v) with [kept_after_body_no_join_env_asks]
   in place of [kept_after_body_no_join_asks]. *)
Definition kept_trace_no_join_env_asks (St : states)
    (Rs : ocaml_state -> readings) (X : expr_readings)
    (Xs : ocaml_state -> expr_readings) (J : join_readings) {Dv : Type}
    (tv : table_view Simplify.decl.Variable_.t Dv)
    (vr : Dv -> variable -> Prop) (Ss : ocaml_state -> switch_readings)
    (Wks : ocaml_state -> in_work) (good : good_type)
    (covered : FlambdaTermLanguage.expr -> Prop) (uses_of : uses_of_type)
    (kept : kept_type) (reads : reads_type) (A : asks_type) (s : ocaml_state)
    (dacc : DAt) (tenv : Typing_env.t) (metadata_of : Kc -> handler_metadata)
    (e_m : FlambdaTermLanguage.expr) (tr : body_trace) : Prop :=
  create_answers_record tr
  /\ create_non_recursive_answers_constructor tr
  (* CR-someday mshinwell: This clause leaves out kept exception handlers.
     [let_cont_kept_no_join_env_asks_monotone_statement] concludes with the
     clause that holds this condition. *)
  /\ th_is_exn (bt_head tr) = false
  /\ exists o : lc_opening,
       body_asks St Rs Xs covered uses_of reads A s tenv metadata_of e_m tr o
       /\ kept_after_body_no_join_env_asks St Rs X Xs J tv vr Ss Wks good
            uses_of kept reads A s dacc tenv metadata_of tr o.

(* ======================================================================== *)
(* 2. The clause of [asks]                                                  *)
(* ======================================================================== *)

(* The clause is [let_cont_kept_no_join_asks_clause]
   (SimplifyLetContKeptNoJoinSpec.v) with [kept_trace_no_join_env_asks] in
   place of [kept_trace_no_join_asks]. *)
Definition let_cont_kept_no_join_env_asks_clause (St : states)
    (Rs : ocaml_state -> readings) (X : expr_readings)
    (Xs : ocaml_state -> expr_readings) (J : join_readings) {Dv : Type}
    (tv : table_view Simplify.decl.Variable_.t Dv)
    (vr : Dv -> variable -> Prop) (Ss : ocaml_state -> switch_readings)
    (Wks : ocaml_state -> in_work) (good : good_type)
    (covered : FlambdaTermLanguage.expr -> Prop) (uses_of : uses_of_type)
    (kept : kept_type) (reads : reads_type) (A : asks_type) (s : ocaml_state)
    (dacc : DAt) (tenv : Typing_env.t) (metadata_of : Kc -> handler_metadata)
    (expr : FlE) (k_m : continuation) (h_m : continuation_handler)
    (body_m : FlambdaTermLanguage.expr) : Prop :=
  (forall (k : Kc) (us : uses_type),
     held St s k -> uses_of s dacc k us -> us = [])
  /\ later_ok St s expr (Simplify.decl.Flambda.Expr.descr expr)
       (fun _ d s1 =>
          forall (handler : NRHt) (occurrences : OCCt)
            (traps can_be_lifted : bool) (down_to_up : dtu_type) (n : nat),
            d
            = Simplify.decl.Flambda.Let_cont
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

(* At the states of record, the clause implies
   [let_cont_kept_no_join_asks_clause], under the premises of
   [kept_handler_accumulator_reads_statement] that are not about one trace. *)
Definition let_cont_kept_no_join_env_asks_gives_statement : Prop :=
  forall (starts : run_start -> Prop) (Rs : ocaml_state -> readings)
    (X : expr_readings) (Xs : ocaml_state -> expr_readings)
    (J : join_readings) (Dv : Type)
    (tv : table_view Simplify.decl.Variable_.t Dv)
    (vr : Dv -> variable -> Prop) (Ss : ocaml_state -> switch_readings)
    (Wks : ocaml_state -> in_work) (Us : ocaml_state -> up_readings)
    (Ws : ocaml_state -> rewrite_readings) (good : good_type)
    (covered : FlambdaTermLanguage.expr -> Prop) (uses_of : uses_of_type)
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
      (body_m : FlambdaTermLanguage.expr),
      let_cont_kept_no_join_env_asks_clause St Rs X Xs J tv vr Ss Wks good
        covered uses_of kept reads A s dacc tenv metadata_of expr k_m h_m
        body_m ->
      let_cont_kept_no_join_asks_clause St Rs X Xs J tv vr Ss Wks good
        covered uses_of kept reads A s dacc tenv metadata_of expr k_m h_m
        body_m.

(* The clause is monotone in [A]. *)
Definition let_cont_kept_no_join_env_asks_monotone_statement : Prop :=
  forall (St : states) (Rs : ocaml_state -> readings) (X : expr_readings)
    (Xs : ocaml_state -> expr_readings) (J : join_readings) (Dv : Type)
    (tv : table_view Simplify.decl.Variable_.t Dv)
    (vr : Dv -> variable -> Prop) (Ss : ocaml_state -> switch_readings)
    (Wks : ocaml_state -> in_work) (good : good_type)
    (covered : FlambdaTermLanguage.expr -> Prop) (uses_of : uses_of_type)
    (kept : kept_type) (reads : reads_type) (A A' : asks_type),
    (forall (s : ocaml_state) (dacc : DAt) (tenv : Typing_env.t)
       (metadata_of : Kc -> handler_metadata) (expr : FlE)
       (e_m : FlambdaTermLanguage.expr),
       A s dacc tenv metadata_of expr e_m ->
       A' s dacc tenv metadata_of expr e_m) ->
    forall (s : ocaml_state) (dacc : DAt) (tenv : Typing_env.t)
      (metadata_of : Kc -> handler_metadata) (expr : FlE)
      (k_m : continuation) (h_m : continuation_handler)
      (body_m : FlambdaTermLanguage.expr),
      let_cont_kept_no_join_env_asks_clause St Rs X Xs J tv vr Ss Wks good
        covered uses_of kept reads A s dacc tenv metadata_of expr k_m h_m
        body_m ->
      let_cont_kept_no_join_env_asks_clause St Rs X Xs J tv vr Ss Wks good
        covered uses_of kept reads A' s dacc tenv metadata_of expr k_m h_m
        body_m.
