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

(* CR mshinwell: the clause [let_cont_one_use_asks_clause], with
   [trace_one_use_asks] and the two definitions of the nest before it
   ([handler_of_one_use_asks], [after_body_one_use_asks]), is a nest
   over the way of the text of [simplify_let_cont]
   (Simplify_let_cont_expr.v): the call [Expr.descr], then the three
   traces of the files SimplifyLetContToBodyTraceSpec.v,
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

(* This file links the clause of [asks] at a [Let_cont] that is not
   recursive and whose handler is simplified under the environment of its
   one inlinable use ([let_cont_asks_clause], SimplifyLetContClausesSpec.v)
   to the theorem of [compute_handler_env] at one inlinable use
   ([handler_one_use_made_statement] of
   SimplifyJoinHandlerOneUseMadeStatesSpec.v). Its clause,
   [let_cont_one_use_asks_clause], asks the premises of that theorem at the
   call of the join, where [let_cont_asks_clause] asks that the accumulator
   of the later call on the handler has a reading with [use_made]: an
   environment made of the one use and the parameters of the handler.
   README.md explains the terms reading, contract, nest of premises on
   calls and states of record, and says which join and meet are meant.

   A trace records what the calls of the text of [simplify_let_cont]
   (Simplify_let_cont_expr.v) return along one stretch of its path. The
   first trace ends at the call on the body, the second at the call on the
   handler, and the third runs from the handler's callback to the call of
   the outer [down_to_up] (SimplifyLetContTo{Body,Handler,End}TraceSpec.v).
   The clause is a nest over the call [Expr.descr] and these three traces.

   The statements are proved in SimplifyLetContHandlerOneUseProofs.v:
   [one_use_at_trace_statement] is the theorem of [compute_handler_env] at
   the call of the join in a second trace, and
   [let_cont_one_use_asks_gives_statement] says that the clause of this
   file gives [let_cont_asks_clause]. Both assume the contract
   [handler_env_texts], the claims of [one_use_groups], and that [good]
   gives [use_good]. *)

From Stdlib Require Import ZArith List.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaValueSpec FlambdaSemanticsSpec FlambdaAlphaSpec FlambdaNominalSpec
  FlambdaBindersSpec FlambdaSubkindSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaBindingTime FlambdaTypingEnv FlambdaTypingEnvSpec
  FlambdaTypingEnvInvariantSpec FlambdaMeetSpec FlambdaMeetKeepsSpec.
From Simplify Require Import Port_monad Kit_laws.
Require Simplify.Simplify_expr Simplify.Simplify_let_cont_expr.
From Simplify.decl Require Continuation Downwards_acc Flambda
  Num_occurrences One_continuation_use Or_unknown Simplified_expr
  Simplify_common.
From SimplifyAgainstModel Require Import SimplifyJoinUseEnvSpec
  SimplifyJoinHandlerOneUseStatesSpec SimplifyJoinHandlerOneUseMadeStatesSpec
  SimplifyJoinHandlerTextSpec.
From SimplifyAgainstModel Require Import SimplifyExprStateLawsSpec
  SimplifyExprInductionSpec.
From SimplifyAgainstModel Require Import SimplifyLetContToBodyTraceSpec
  SimplifyLetContToHandlerTraceSpec SimplifyLetContToEndTraceSpec
  SimplifyLetContClausesSpec.
(* The names of the states, last. *)
From SimplifyAgainstModel Require Import SimplifyStatesSpec
  SimplifyCodesDecl SimplifyReachedSpec SimplifyTextCallsSpec.
Import ListNotations.

Local Abbreviation DAt := Simplify.decl.Downwards_acc.t.
Local Abbreviation SEt := Simplify.decl.Simplified_expr.t.
Local Abbreviation Kc := Simplify.decl.Continuation.t.
Local Abbreviation FlE := Simplify.decl.Flambda.Expr.t.
Local Abbreviation Ut := Simplify.decl.One_continuation_use.t.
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
(* 1. The theorem of the join at one inlinable use, at a trace              *)
(* ======================================================================== *)

(* The assumptions of [handler_one_use_made_statement] that do not depend
   on a trace: the eight claims [one_use_claims] on declared calls, and the
   law [port_u_env_follows] that the environment of the text of a use held
   is the same at a later state (both in
   SimplifyJoinHandlerOneUseStatesSpec.v). *)
Definition one_use_groups (St : states) (Xs : ocaml_state -> expr_readings)
    (J : join_readings) : Prop :=
  one_use_claims St Xs J /\ port_u_env_follows St Xs.

(* Premises of [handler_one_use_made_statement] at the declared call of the
   join of [pp] ([join_computation]), asked from its state [hp_u18 pp]: the
   list of uses is [use], whose typing environment has the reading
   [tenv_use] and whose argument types give [args] ([garg_types_read]). *)
Definition handler_one_use_asks (St : states) (Rs : ocaml_state -> readings)
    (X : expr_readings) (Xs : ocaml_state -> expr_readings)
    (J : join_readings) {Dv Dn : Type}
    (tv : table_view Simplify.decl.Variable_.t Dv)
    (vr : Dv -> variable -> Prop)
    (tnm : table_view Simplify.decl.Name.t Dn) (nmr : Dn -> name -> Prop)
    (Vs : ocaml_state -> Simplify.decl.Variable_.t -> variable)
    (tr : body_trace) (o : lc_opening) (pp : handler_prep) (use : Ut)
    (tenv_use : Typing_env.t) (args : list simple) : Prop :=
  let md := hp_mid pp in
  hm_use_list md = [use]
  /\ port_use_env_whole_premise_with_definition St Rs X Xs J tv vr tnm nmr Vs
       None (th_params (bt_head tr)) use tenv_use args (lo_params o)
       (lo_kinds o) (hp_u18 pp)
  /\ use_inlinable_from St use (hp_u18 pp)
  /\ no_extra_params_from St J (hp_lifted_epa pp) (hp_u18 pp)
  /\ one_use_asks_calls St Rs Xs None (th_params (bt_head tr)) use
       (hh_consts (hm_head md)) (hp_u18 pp).

(* The theorem [handler_one_use_made_statement] at the declared call of the
   join in a second trace [ht], at the states of record: the typing
   environment that the join answers has, at the state after the call, a
   reading with [use_made] of the use. *)
Definition one_use_at_trace_statement : Prop :=
  forall (starts : run_start -> Prop) (Rs : ocaml_state -> readings)
    (X : expr_readings) (Xs : ocaml_state -> expr_readings)
    (J : join_readings) (Dv Dn : Type)
    (tv : table_view Simplify.decl.Variable_.t Dv)
    (vr : Dv -> variable -> Prop)
    (tnm : table_view Simplify.decl.Name.t Dn) (nmr : Dn -> name -> Prop)
    (Vs : ocaml_state -> Simplify.decl.Variable_.t -> variable)
    (good : good_type) (tr : body_trace) (o : lc_opening)
    (ht : handler_trace) (use : Ut) (tenv_use : Typing_env.t)
    (args : list simple),
    let St := record_states starts in
    handler_env_texts ->
    one_use_groups St Xs J ->
    (forall (tenv : Typing_env.t) (statics : static_env) (valuation : env),
       good tenv statics valuation -> use_good tenv statics valuation) ->
    handler_trace_holds St tr ht ->
    handler_end_held St tr ht ->
    handler_one_use_asks St Rs X Xs J tv vr tnm nmr Vs tr o (ht_prep ht) use
      tenv_use args ->
    exists target : Typing_env.t,
      env_reads (Rs (ht_u19 ht))
        (port_de_te Xs (ht_u19 ht) (JPd.handler_env (ht_join ht))) target
      /\ use_made good tenv_use (lo_params o) (lo_kinds o) args target.

(* ======================================================================== *)
(* 2. The nest of the clause                                                *)
(* ======================================================================== *)

(* What the clause asks at the call on the handler, after a second trace
   [ht]: [handler_one_use_asks] of some use, and the conditions of
   [handler_asks] (SimplifyLetContClausesSpec.v) on the recorded use, the
   parameters and the metadata. Where [handler_asks] asks [use_made] and
   [typing_env_fits] of some [target], this asks the conditions at the call
   on the handler and after it of every [target] with [use_made] that is a
   reading of the environment that the join answers, after its call. *)
Definition handler_of_one_use_asks (St : states)
    (Rs : ocaml_state -> readings) (X : expr_readings)
    (Xs : ocaml_state -> expr_readings) (J : join_readings) {Dv Dn : Type}
    (tv : table_view Simplify.decl.Variable_.t Dv)
    (vr : Dv -> variable -> Prop)
    (tnm : table_view Simplify.decl.Name.t Dn) (nmr : Dn -> name -> Prop)
    (Vs : ocaml_state -> Simplify.decl.Variable_.t -> variable)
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
         /\ accumulator_reads (Rs (ht_u34 ht)) (ht_dacc_h ht) target
         /\ (forall k : Kc, uses_of (ht_u34 ht) (ht_dacc_h ht) k [])
         /\ A (ht_u34 ht) (ht_dacc_h ht) target metadata_h
              (th_hexpr (bt_head tr)) (lo_handler o)
         /\ after_handler_asks St Rs Xs Ss Wks good uses_of kept s dacc tenv
              tr o s0 dacc0 se0 ht target metadata_h.

(* [after_body_asks] (SimplifyLetContClausesSpec.v) with
   [handler_of_one_use_asks] in the place of [handler_asks]: what the clause
   asks of every state, accumulator and simplified expression that the body
   hands its callback under [down_post]. *)
Definition after_body_one_use_asks (St : states)
    (Rs : ocaml_state -> readings) (X : expr_readings)
    (Xs : ocaml_state -> expr_readings) (J : join_readings) {Dv Dn : Type}
    (tv : table_view Simplify.decl.Variable_.t Dv)
    (vr : Dv -> variable -> Prop)
    (tnm : table_view Simplify.decl.Name.t Dn) (nmr : Dn -> name -> Prop)
    (Vs : ocaml_state -> Simplify.decl.Variable_.t -> variable)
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
         handler_of_one_use_asks St Rs X Xs J tv vr tnm nmr Vs Ss Wks good
           uses_of kept reads A s dacc tenv metadata_of tr o s0 dacc0 se0 ht.

(* [trace_asks] with [after_body_one_use_asks] in the place of
   [after_body_asks]: what the clause asks of a first trace. *)
Definition trace_one_use_asks (St : states) (Rs : ocaml_state -> readings)
    (X : expr_readings) (Xs : ocaml_state -> expr_readings)
    (J : join_readings) {Dv Dn : Type}
    (tv : table_view Simplify.decl.Variable_.t Dv)
    (vr : Dv -> variable -> Prop)
    (tnm : table_view Simplify.decl.Name.t Dn) (nmr : Dn -> name -> Prop)
    (Vs : ocaml_state -> Simplify.decl.Variable_.t -> variable)
    (Ss : ocaml_state -> switch_readings) (Wks : ocaml_state -> in_work)
    (good : good_type) (covered : FlambdaTermLanguage.expr -> Prop)
    (uses_of : uses_of_type) (kept : kept_type) (reads : reads_type)
    (A : asks_type) (s : ocaml_state) (dacc : DAt) (tenv : Typing_env.t)
    (metadata_of : Kc -> handler_metadata) (e_m : FlambdaTermLanguage.expr)
    (tr : body_trace) : Prop :=
  create_answers_record tr
  /\ create_non_recursive_answers_constructor tr
  /\ exists o : lc_opening,
       body_asks St Rs Xs covered uses_of reads A s tenv metadata_of e_m tr o
       /\ after_body_one_use_asks St Rs X Xs J tv vr tnm nmr Vs Ss Wks good
            uses_of kept reads A s dacc tenv metadata_of tr o.

(* ======================================================================== *)
(* 3. The clause of [asks]                                                  *)
(* ======================================================================== *)

(* The clause of [asks] of this file: [let_cont_asks_clause]
   (SimplifyLetContClausesSpec.v) with [trace_one_use_asks] in the place of
   [trace_asks]. The readings of [handler_one_use_made_statement] that the
   induction over a term does not have ([X], [J], [tv], [vr], [tnm], [nmr]
   and [Vs]) are arguments. No statement of this folder gives this clause of a
   run of the compiler. *)
Definition let_cont_one_use_asks_clause (St : states)
    (Rs : ocaml_state -> readings) (X : expr_readings)
    (Xs : ocaml_state -> expr_readings) (J : join_readings) {Dv Dn : Type}
    (tv : table_view Simplify.decl.Variable_.t Dv)
    (vr : Dv -> variable -> Prop)
    (tnm : table_view Simplify.decl.Name.t Dn) (nmr : Dn -> name -> Prop)
    (Vs : ocaml_state -> Simplify.decl.Variable_.t -> variable)
    (Ss : ocaml_state -> switch_readings) (Wks : ocaml_state -> in_work)
    (good : good_type) (covered : FlambdaTermLanguage.expr -> Prop)
    (uses_of : uses_of_type) (kept : kept_type) (reads : reads_type)
    (A : asks_type) (s : ocaml_state) (dacc : DAt) (tenv : Typing_env.t)
    (metadata_of : Kc -> handler_metadata) (expr : FlE) (k_m : continuation)
    (h_m : continuation_handler) (body_m : FlambdaTermLanguage.expr) : Prop :=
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
                 trace_one_use_asks St Rs X Xs J tv vr tnm nmr Vs Ss Wks good
                   covered uses_of kept reads A s dacc tenv metadata_of
                   (Let_cont_non_recursive k_m h_m body_m) tr).

(* ======================================================================== *)
(* 4. The statements of the clause                                          *)
(* ======================================================================== *)

(* At the states of record, [let_cont_one_use_asks_clause] gives
   [let_cont_asks_clause]. *)
Definition let_cont_one_use_asks_gives_statement : Prop :=
  forall (starts : run_start -> Prop) (Rs : ocaml_state -> readings)
    (X : expr_readings) (Xs : ocaml_state -> expr_readings)
    (J : join_readings) (Dv Dn : Type)
    (tv : table_view Simplify.decl.Variable_.t Dv)
    (vr : Dv -> variable -> Prop)
    (tnm : table_view Simplify.decl.Name.t Dn) (nmr : Dn -> name -> Prop)
    (Vs : ocaml_state -> Simplify.decl.Variable_.t -> variable)
    (Ss : ocaml_state -> switch_readings) (Wks : ocaml_state -> in_work)
    (good : good_type) (covered : FlambdaTermLanguage.expr -> Prop)
    (uses_of : uses_of_type) (kept : kept_type) (reads : reads_type)
    (A : asks_type),
    let St := record_states starts in
    handler_env_texts ->
    one_use_groups St Xs J ->
    (forall (tenv : Typing_env.t) (statics : static_env) (valuation : env),
       good tenv statics valuation -> use_good tenv statics valuation) ->
    forall (s : ocaml_state) (dacc : DAt) (tenv : Typing_env.t)
      (metadata_of : Kc -> handler_metadata) (expr : FlE)
      (k_m : continuation) (h_m : continuation_handler)
      (body_m : FlambdaTermLanguage.expr),
      let_cont_one_use_asks_clause St Rs X Xs J tv vr tnm nmr Vs Ss Wks good
        covered uses_of kept reads A s dacc tenv metadata_of expr k_m h_m
        body_m ->
      let_cont_asks_clause St Rs Xs Ss Wks good covered uses_of kept reads A
        s dacc tenv metadata_of expr k_m h_m body_m.

(* If [A] implies [A'], the clause at [A] gives the clause at [A']. *)
Definition let_cont_one_use_asks_monotone_statement : Prop :=
  forall (St : states) (Rs : ocaml_state -> readings) (X : expr_readings)
    (Xs : ocaml_state -> expr_readings) (J : join_readings) (Dv Dn : Type)
    (tv : table_view Simplify.decl.Variable_.t Dv)
    (vr : Dv -> variable -> Prop)
    (tnm : table_view Simplify.decl.Name.t Dn) (nmr : Dn -> name -> Prop)
    (Vs : ocaml_state -> Simplify.decl.Variable_.t -> variable)
    (Ss : ocaml_state -> switch_readings) (Wks : ocaml_state -> in_work)
    (good : good_type) (covered : FlambdaTermLanguage.expr -> Prop)
    (uses_of : uses_of_type) (kept : kept_type) (reads : reads_type)
    (A A' : asks_type),
    (forall (s : ocaml_state) (dacc : DAt) (tenv : Typing_env.t)
       (metadata_of : Kc -> handler_metadata) (expr : FlE)
       (e_m : FlambdaTermLanguage.expr),
       A s dacc tenv metadata_of expr e_m ->
       A' s dacc tenv metadata_of expr e_m) ->
    forall (s : ocaml_state) (dacc : DAt) (tenv : Typing_env.t)
      (metadata_of : Kc -> handler_metadata) (expr : FlE)
      (k_m : continuation) (h_m : continuation_handler)
      (body_m : FlambdaTermLanguage.expr),
      let_cont_one_use_asks_clause St Rs X Xs J tv vr tnm nmr Vs Ss Wks good
        covered uses_of kept reads A s dacc tenv metadata_of expr k_m h_m
        body_m ->
      let_cont_one_use_asks_clause St Rs X Xs J tv vr tnm nmr Vs Ss Wks good
        covered uses_of kept reads A' s dacc tenv metadata_of expr k_m h_m
        body_m.
