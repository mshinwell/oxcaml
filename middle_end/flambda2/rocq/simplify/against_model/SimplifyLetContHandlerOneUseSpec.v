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

(* THE WAY DOWN OF A [Let_cont] THAT IS NOT RECURSIVE AND WHOSE HANDLER
   IS SIMPLIFIED UNDER THE ENVIRONMENT OF ITS ONE INLINABLE USE: THE
   LANDED STATEMENT OF [compute_handler_env] APPLIED AT THE CALL OF
   THE TRACE. Definitions and three statements; the proofs are in
   SimplifyLetContHandlerOneUseProofs.v.

   WHY. The clause of this form ([let_cont_asks_clause],
   SimplifyLetContClausesSpec.v) asks, as a condition of the call on
   the handler, that the accumulator reads as an environment made of
   the one use ([use_made]); its head says that this is to be
   derived from the theorem of [compute_handler_env] at one
   inlinable use when that theorem is in the tree at the states of
   record. It is ([handler_one_use_made_statement],
   SimplifyJoinHandlerOneUseMadeStatesSpec.v, of the TEXT of the
   function). This file makes the link.

   WHAT IS STATED.
   1. [one_use_at_trace_statement]: THAT STATEMENT AT THE DECLARED CALL
      OF A SECOND TRACE (SimplifyLetContToHandlerTraceSpec.v), by the
      contract that the declared function answers as its text
      ([handler_env_texts], SimplifyJoinHandlerTextSpec.v): the
      typing environment of the text of the environment that the
      join answered reads, at the state after the call, as an
      environment that has [use_made] of the one use. TWO PREMISES
      ARE ON THE TRACE (both of SimplifyLetContToHandlerTraceSpec.v).
      [handler_trace_holds]: it is a second trace, whole, after the
      first trace. Where it starts ([head_start]), the state where
      the callback of the body is called has [ok], comes after the
      state where the first trace ends and holds what the callback
      is called on. Its four parts ([head_holds], [mid_holds],
      [prep_holds], [end_holds]): each of the thirty-four
      computations of the text returned what the trace has, and of
      their answers: the test of lifting did not answer "lifting
      out of", the uses of the continuation were recorded, its sort
      was [Normal_or_exn], and the answer of the declared call of
      the join says "a single inlinable use"; and ONE EQUATION ON
      THE FUEL, the first conjunct of [prep_holds]: the execution
      fuel of the first trace, as a structural fuel, IS EXACTLY
      THREE UNITS AROUND THE FUEL THAT THE RECORD OF THE PREPARATION
      OF THIS SECOND TRACE HAS ([hp_f4]):
      [fuel_of_nat (th_n (bt_head tr)) = More (More (More (hp_f4 pp)))]
      where [pp] is [ht_prep ht]. It is no lower bound: what is
      left after the three units is that field of that record.
      [handler_end_held]: the state where the trace ends has [ok],
      comes after the state where it starts and holds the
      accumulator of the handler and the handler; and the state of
      the declared call of the join has [ok] and holds what that
      call is given (the list of the uses, the environment at the
      fork, the lifted constants, the parameters, and the extra
      parameters and arguments of the lifting). That the state of
      the call has [ok] and holds what the call is given is had
      from this second premise.
   2. [let_cont_one_use_asks_gives_statement]: a clause of [asks] in
      which the conditions on the caller of the landed statement are
      asked at that call ([let_cont_one_use_asks_clause]) GIVES
      [let_cont_asks_clause].
   3. [let_cont_one_use_asks_monotone_statement].

   REACH IS NOT GAINED HERE. The landed statement says of its own
   premise (the head of SimplifyJoinHandlerOneUseStatesSpec.v) that
   its first nest asks of each equation and of each meet of the
   loop that it keeps the simples at the normal name mode, of which
   the landed form is recorded as false of the compiler
   ([equation_terms] of [environments]) and which nothing shows of
   those calls in a run (a count on runs was made, and is not the
   premise: the head of SimplifyJoinEquationsMachineSpec.v, at the
   words WHAT A COUNT ON RUNS FOUND AT THE CALLS OF THE LOOP); and
   that its second nest asks of a meet what is known false of some
   meets. That premise is asked here as
   it is asked there
   ([port_use_env_whole_premise_with_definition], in
   [handler_one_use_asks]). So the clause of this file is not shown
   of a run of the compiler, and nothing here says that it holds of
   one. WHAT THE LINK IS FOR: the condition on the environment of the
   handler is derived from the landed statement and asked no longer;
   a later form of that statement, with a premise that is shown of
   a run, is to take its place here.

   WHAT IS THEN SHOWN, of the environment of the handler: [use_made]
   of an environment that the answer of the join reads as, and that
   this environment fits.

   WHAT STAYS ASKED, of the run, at the call on the handler
   ([handler_of_one_use_asks]):
   - THE CONDITIONS ON THE CALLER OF THE LANDED STATEMENT, at the call
     of the join ([handler_one_use_asks]): the uses are one use; THE
     PACKAGED PREMISE OF THE ENVIRONMENT OF A USE, WHOLE, at the state
     of that call (it has claims and laws of every state beside its
     start, and the landed files have no statement that takes it
     apart); the use is inlinable; there is no extra parameter; the
     nest of the addition of the lifted constants
     ([one_use_asks_calls]: the typing environment after the
     addition reads as every environment of the model that the one
     before read as);
   - what [uses_of] says is recorded for the continuation made is
     that one use; its environment knows no parameter;
   - OF EVERY ENVIRONMENT THAT THE ANSWER OF THE JOIN READS AS, at the
     state after its call, and that has [use_made]: THE ACCUMULATOR
     OF THE CALL ON THE HANDLER READS AS IT. Between the two the text
     calls [DE.with_code_age_relation] and
     [DE.bump_current_level_scope] on the environment and puts it in
     the accumulator ([DA.with_denv]), whose uses are then reset and
     which then enters the flow; nothing here says what those calls
     do;
   - as in [let_cont_asks_clause]: the seven conditions that select
     the branch, every other reading, the data at the end.

   NOT COVERED, as the landed statement: extra parameters; constants
   lifted after the fork where adding them loses a reading. Where a
   constant so added defines a name that the environment of the use
   does not know, [use_made] does not hold of a reading that knows
   that name: it says that the environment knows the names of the
   use and the parameters, and no other. BY A COUNT ON THE TESTS AND
   ON THE STANDARD LIBRARY (no file of this tree records it): a
   symbol is defined in the environment that the join answers and
   not in the environment of the use at 16 of the 2454 calls of this
   arm on the tree's test units at the default flags, and at 45 of
   the 10212 on the standard library as the tree builds it; each
   such symbol is of a constant lifted after the fork. THE DEFAULT
   FLAGS RUN THE BINARY JOIN AND THE MEET OF types/meet_and_join.ml,
   WHICH THE MODEL HAS NOT (README.md of this folder, at the words
   WHICH JOIN AND WHICH MEET). No count under the n-way join is
   given here.

   WHAT THE STATEMENTS TAKE AS PREMISES, beside the clause:
   - ONE CONTRACT, ASSUMED ([handler_env_texts]): the declared
     [compute_handler_env] answers as its text;
   - THE CLAIMS AND THE LAW OF THE LANDED STATEMENT THAT ARE OF NO CALL
     ([one_use_groups]: the eight claims [one_use_claims], and the
     law that the environment of the text of a use held follows the
     states; each ASSUMED, as the landed file says);
   - THE HYPOTHESIS OF THE MODEL ALONE of the landed statement: [good]
     gives [use_good]. (The theorems of the kept form, in other
     files, take the converse.)
   The readings of the landed statement that the induction over a
   term does not have ([X], [J], the two views of the tables and
   the reading of a variable at a state) are arguments of the clause
   and of the statements.

   This file names functions of the Rocq text of Simplify and writes
   out none of them. ITS NEST NAMES THE TRACES IN THE ORDER OF THE
   PATH OF THAT TEXT: the CR above is for that.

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
From SimplifyPortAgainstModel Require Import SimplifyLetContToBodyTraceSpec
  SimplifyLetContToHandlerTraceSpec SimplifyLetContToEndTraceSpec
  SimplifyLetContClausesSpec.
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
(* 1. The landed statement of the function at one inlinable use, at the     *)
(*    declared call of a trace                                              *)
(* ======================================================================== *)

(* THE CLAIMS AND THE LAW OF THE LANDED STATEMENT THAT ARE OF NO CALL
   (SimplifyJoinHandlerOneUseStatesSpec.v): the eight claims in the
   form of the states, and the law that the environment of the text
   of a use held follows the states. Each is ASSUMED, as that file
   says. *)
Definition one_use_groups (St : states) (Xs : ocaml_state -> expr_readings)
    (J : join_readings) : Prop :=
  one_use_claims St Xs J /\ port_u_env_follows St Xs.

(* THE CONDITIONS ON THE CALLER OF THE LANDED STATEMENT
   ([handler_one_use_made_statement],
   SimplifyJoinHandlerOneUseMadeStatesSpec.v), AT THE CALL OF THE JOIN OF
   A PREPARATION ([join_computation]), from the state [hp_u18] of
   that call; for a use, the environment and the arguments that it
   reads as. They are the parts of its whole premise
   ([port_handler_one_use_premise_parts_statement]) but the two of
   [one_use_groups] and what the state holds: THE USES ARE THAT ONE
   USE; the packaged premise of the environment of a use with the
   definition, WHOLE
   ([port_use_env_whole_premise_with_definition]: it has claims and
   laws of every state beside its start); the use is inlinable;
   there is no extra parameter; the nest of the addition of the
   lifted constants ([one_use_asks_calls]). *)
Definition handler_one_use_asks (St : states) (Rs : ocaml_state -> readings)
    (X : expr_readings) (Xs : ocaml_state -> expr_readings)
    (J : join_readings) {Dv Dn : Type}
    (tv : table_view SimplifyPort.decl.Variable_.t Dv)
    (vr : Dv -> variable -> Prop)
    (tnm : table_view SimplifyPort.decl.Name.t Dn) (nmr : Dn -> name -> Prop)
    (Vs : ocaml_state -> SimplifyPort.decl.Variable_.t -> variable)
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

(* THE LANDED STATEMENT AT THE DECLARED CALL OF A SECOND TRACE, at the
   states of record. Under the contract that the declared
   [compute_handler_env] answers as its text ([handler_env_texts],
   SimplifyJoinHandlerTextSpec.v), the claims and the law of
   [one_use_groups], and the hypothesis of the model alone ([good]
   gives [use_good]); OF A SECOND TRACE AFTER A FIRST ONE, TWO
   PREMISES ([handler_trace_holds]: the trace is whole, with what it
   has of its start, of its thirty-four computations and of the fuel
   of the first trace, as the head says, 1;
   [handler_end_held]: the state where it ends has [ok], comes after
   the state where it starts and holds the accumulator of the
   handler and the handler, and the state of the declared call of
   the join has [ok] and holds what that call is given): where the
   conditions above ([handler_one_use_asks]) hold at the call of the
   join of the trace, the typing environment of the text of the
   environment that the join answered reads, at the state after the
   call, as an environment of the model that has [use_made] of the
   use. *)
Definition one_use_at_trace_statement : Prop :=
  forall (starts : run_start -> Prop) (Rs : ocaml_state -> readings)
    (X : expr_readings) (Xs : ocaml_state -> expr_readings)
    (J : join_readings) (Dv Dn : Type)
    (tv : table_view SimplifyPort.decl.Variable_.t Dv)
    (vr : Dv -> variable -> Prop)
    (tnm : table_view SimplifyPort.decl.Name.t Dn) (nmr : Dn -> name -> Prop)
    (Vs : ocaml_state -> SimplifyPort.decl.Variable_.t -> variable)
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
(* 2. The nest of the clause of [asks], with the conditions of the landed   *)
(*    statement                                                             *)
(* ======================================================================== *)

(* AT THE CALL ON THE HANDLER, of a second trace [ht]. For a use, the
   environment and the arguments that it reads as, and a metadata:
   the conditions on the caller of the landed statement
   ([handler_one_use_asks]); whatever [uses_of] says is recorded for
   the continuation made is that one use; its environment knows no
   parameter; the metadata has the given one at every continuation
   held at the outer call; and, OF EVERY ENVIRONMENT [target] THAT THE
   ANSWER OF THE JOIN READS AS, at the state after its call, AND THAT
   HAS [use_made]: the handler reads; THE ACCUMULATOR OF THE CALL ON
   THE HANDLER READS AS [target]; no use is recorded; the terms
   inside ask ([A]); and [after_handler_asks]. *)
Definition handler_of_one_use_asks (St : states)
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
         /\ accumulator_reads (Rs (ht_u34 ht)) (ht_dacc_h ht) target
         /\ (forall k : Kc, uses_of (ht_u34 ht) (ht_dacc_h ht) k [])
         /\ A (ht_u34 ht) (ht_dacc_h ht) target metadata_h
              (th_hexpr (bt_head tr)) (lo_handler o)
         /\ after_handler_asks St Rs Xs Ss Wks good uses_of kept s dacc tenv
              tr o s0 dacc0 se0 ht target metadata_h.

(* AT WHATEVER THE BODY'S [down_post] HANDS ITS CALLBACK:
   [after_body_asks] with [handler_of_one_use_asks]. *)
Definition after_body_one_use_asks (St : states)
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
         handler_of_one_use_asks St Rs X Xs J tv vr tnm nmr Vs Ss Wks good
           uses_of kept reads A s dacc tenv metadata_of tr o s0 dacc0 se0 ht.

(* OF A FIRST TRACE, WHOLE: [trace_asks] with
   [after_body_one_use_asks]. *)
Definition trace_one_use_asks (St : states) (Rs : ocaml_state -> readings)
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
       /\ after_body_one_use_asks St Rs X Xs J tv vr tnm nmr Vs Ss Wks good
            uses_of kept reads A s dacc tenv metadata_of tr o.

(* ======================================================================== *)
(* 3. The clause of [asks], with the conditions of the landed statement     *)
(* ======================================================================== *)

(* THE CLAUSE OF [asks] AT A [Let_cont] THAT IS NOT RECURSIVE AND WHOSE
   HANDLER IS SIMPLIFIED UNDER THE ENVIRONMENT OF ITS ONE INLINABLE
   USE: [let_cont_asks_clause] of SimplifyLetContClausesSpec.v with
   [trace_one_use_asks] in the place of [trace_asks]. The readings of
   the landed statement that the induction does not have ([X], [J],
   [tv], [vr], [tnm], [nmr], [Vs]) are arguments. *)
Definition let_cont_one_use_asks_clause (St : states)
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
                 trace_one_use_asks St Rs X Xs J tv vr tnm nmr Vs Ss Wks good
                   covered uses_of kept reads A s dacc tenv metadata_of
                   (Let_cont_non_recursive k_m h_m body_m) tr).

(* ======================================================================== *)
(* 4. The statements of the clause                                          *)
(* ======================================================================== *)

(* THE CLAUSE WITH THE CONDITIONS OF THE LANDED STATEMENT GIVES THE CLAUSE
   OF THE FORM ([let_cont_asks_clause], SimplifyLetContClausesSpec.v),
   at the states of record, under the contract of the text of
   [compute_handler_env], the claims and the law of [one_use_groups]
   and the hypothesis of the model alone. *)
Definition let_cont_one_use_asks_gives_statement : Prop :=
  forall (starts : run_start -> Prop) (Rs : ocaml_state -> readings)
    (X : expr_readings) (Xs : ocaml_state -> expr_readings)
    (J : join_readings) (Dv Dn : Type)
    (tv : table_view SimplifyPort.decl.Variable_.t Dv)
    (vr : Dv -> variable -> Prop)
    (tnm : table_view SimplifyPort.decl.Name.t Dn) (nmr : Dn -> name -> Prop)
    (Vs : ocaml_state -> SimplifyPort.decl.Variable_.t -> variable)
    (Ss : ocaml_state -> switch_readings) (Wks : ocaml_state -> in_work)
    (good : good_type) (covered : FlambdaModel.expr -> Prop)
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
      (body_m : FlambdaModel.expr),
      let_cont_one_use_asks_clause St Rs X Xs J tv vr tnm nmr Vs Ss Wks good
        covered uses_of kept reads A s dacc tenv metadata_of expr k_m h_m
        body_m ->
      let_cont_asks_clause St Rs Xs Ss Wks good covered uses_of kept reads A
        s dacc tenv metadata_of expr k_m h_m body_m.

(* THE CLAUSE GIVES MORE OF A LARGER [A]. *)
Definition let_cont_one_use_asks_monotone_statement : Prop :=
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
      let_cont_one_use_asks_clause St Rs X Xs J tv vr tnm nmr Vs Ss Wks good
        covered uses_of kept reads A s dacc tenv metadata_of expr k_m h_m
        body_m ->
      let_cont_one_use_asks_clause St Rs X Xs J tv vr tnm nmr Vs Ss Wks good
        covered uses_of kept reads A' s dacc tenv metadata_of expr k_m h_m
        body_m.
