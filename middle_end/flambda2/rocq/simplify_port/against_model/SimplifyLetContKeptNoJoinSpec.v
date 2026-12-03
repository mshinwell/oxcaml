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

(* CR mshinwell: the clause [let_cont_kept_no_join_asks_clause], with
   [kept_trace_no_join_asks] and the two definitions of the nest
   before it ([kept_handler_no_join_asks],
   [kept_after_body_no_join_asks]), is a nest over the way of the
   text of [simplify_let_cont] (Simplify_let_cont_expr.v): the call
   [Expr.descr], then the three traces of the files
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
   IS KEPT, WHERE NO JOIN IS MADE: THE LANDED STATEMENT OF
   [compute_handler_env] APPLIED AT THE CALL OF THE TRACE. Definitions
   and four statements; the proofs are in
   SimplifyLetContKeptNoJoinProofs.v.

   WHICH RUNS. With two uses or more the text of
   [Join_points.compute_handler_env] reads the flag of the join at
   join points; where it is off, no join is made, and the handler is
   simplified under the environment of the [Let_cont] with the
   parameters at the unknown types of their subkinds. The landed
   statement of that case at the states of record is
   [handler_no_join_machine_statement]
   (SimplifyJoinHandlerNoJoinStatesSpec.v), of the TEXT of the
   function: if it returns, the typing environment of the text of
   the environment that it answers reads, at the state after, as an
   environment that has [handler_made].

   WHAT IS STATED.
   1. [kept_no_join_at_trace_statement]: THAT STATEMENT AT THE
      DECLARED CALL OF A SECOND TRACE on the arm of a handler that is
      kept (SimplifyLetContToKeptHandlerTraceSpec.v), by the contract
      that the declared function answers as its text
      ([handler_env_texts], SimplifyJoinHandlerTextSpec.v). That the
      state of the call has [ok] and holds what the call is given is
      had from the trace.
   2. [let_cont_kept_no_join_asks_gives_statement]: a clause of
      [asks] in which the conditions on the caller of the landed
      statement are asked at that call
      ([let_cont_kept_no_join_asks_clause]) GIVES the clause with
      the environment of the handler said
      ([let_cont_kept_join_asks_clause],
      SimplifyLetContKeptJoinClausesSpec.v), on its side with no
      join.
   3. [let_cont_kept_no_join_asks_gives_kept_statement]: so it gives
      the clause of the kept form ([let_cont_kept_asks_clause]).
   4. [let_cont_kept_no_join_asks_monotone_statement].

   WHAT IS THEN SHOWN, beside what SimplifyLetContKeptJoinClausesSpec.v
   shows: [handler_made] of an environment that the answer of the
   join reads as; and from it, that this environment keeps the
   environment of the outer call ([typing_env_kept]), that what may
   occur in terms under that one may under it, and that it fits.

   WHAT STAYS ASKED, of the run, at the call on the handler
   ([kept_handler_no_join_asks]):
   - THE CONDITIONS ON THE CALLER OF THE LANDED STATEMENT, at the call
     of the join ([handler_no_join_asks]): two uses or more; THE FLAG
     OF THE JOIN AT JOIN POINTS IS OFF, from the states after that
     call; no extra parameter; the nest of the calls inside the
     function ([no_join_asks_calls]); and the start: the typing
     environment of the text of the environment of the fork reads
     as the environment of the outer call, the parameters read as
     those of the opening with their kinds, that environment fits
     and knows no parameter, the parameters are distinct;
   - what [uses_of] says is recorded for the continuation made is
     the applications; a valuation that is [good] at the environment
     of an application has [use_good] at the environment of the
     outer call;
   - OF EVERY ENVIRONMENT THAT THE ANSWER OF THE JOIN READS AS, at the
     state after its call, and that has [handler_made]: THE
     ACCUMULATOR OF THE CALL ON THE HANDLER READS AS IT. Between the
     two the text calls [DE.with_code_age_relation],
     [DE.bump_current_level_scope] and
     [Unbox_continuation_params.make_decisions] on the environment
     and puts it in the accumulator; nothing here says what those
     calls do;
   - as in the kept clause: the eight conditions that select the
     branch, every other reading, the data at the end.

   WHAT THE STATEMENTS TAKE AS PREMISES, beside the clause: ONE
   CONTRACT, ASSUMED ([handler_env_texts]: the declared
   [compute_handler_env] answers as its text); THE LAWS AND THE
   CLAIMS OF THE LANDED STATEMENT ([no_join_groups]: its head says
   which are assumed); in 3, [reading_follows] and that [use_good]
   gives [good]. The readings [X], [J] and the two views of the
   tables are arguments. REACH IS NOT GAINED HERE: among those claims
   is the claim of an equation without the simples
   ([port_equation_sound_claims], through [unknown_types_groups]);
   and the clause asks, in the nest of the calls inside the
   function ([no_join_asks_calls], which has the nest of the
   parameters given the unknown types), that each equation of that
   nest keeps the simples at the normal name mode. The head of
   SimplifyJoinUnknownTypesStatesSpec.v says that the landed form
   of that premise is recorded as false of the compiler
   ([equation_terms] of [environments]) and that nothing shows it
   of those equations in a run.

   NOT COVERED HERE: a run in which a join is made (the clause of
   SimplifyLetContKeptJoinClausesSpec.v asks the guarantee of the
   join: proved for the n-way join; the binary join, which is the
   default, is not modelled); a kept exception handler.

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
From SimplifyPortAgainstModel Require Import SimplifyLetContToBodyTraceSpec
  SimplifyLetContToHandlerTraceSpec SimplifyLetContToKeptHandlerTraceSpec
  SimplifyLetContToEndTraceSpec SimplifyLetContClausesSpec
  SimplifyLetContRecursiveClausesSpec SimplifyLetContKeptClausesSpec
  SimplifyLetContKeptJoinClausesSpec.
(* The names of the states, last. *)
From SimplifyPortAgainstModel Require Import SimplifyStatesSpec
  SimplifyCodesDecl SimplifyReachedSpec SimplifyTextCallsSpec.
Import ListNotations.

Local Abbreviation DAt := SimplifyPort.decl.Downwards_acc.t.
Local Abbreviation SEt := SimplifyPort.decl.Simplified_expr.t.
Local Abbreviation Kc := SimplifyPort.decl.Continuation.t.
Local Abbreviation FlE := SimplifyPort.decl.Flambda.Expr.t.
Local Abbreviation RIt := SimplifyPort.decl.Apply_cont_rewrite_id.t.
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
(* 1. The landed statement of the function where no join is made, at the    *)
(*    declared call of a trace                                              *)
(* ======================================================================== *)

(* THE CONDITIONS ON THE CALLER OF THE LANDED STATEMENT
   ([handler_no_join_machine_statement],
   SimplifyJoinHandlerNoJoinStatesSpec.v), AT THE CALL OF THE JOIN OF A
   PREPARATION ([join_computation]: no replay history, no scope to
   cut after, the uses of the continuation, not recursive, the
   environment of the fork, the constants lifted, the parameters, the
   extra parameters and arguments of the lifting), from the state
   [hp_u18] of that call. They are the parts of its whole premise
   but the laws and the claims, that the state has [ok] and what it
   holds: there are two uses or more; the flag of the join at join
   points is off ([join_flag_off_from]); there is no extra parameter
   ([no_extra_params_from]); the nest of the calls
   ([no_join_asks_calls]); and the start ([no_join_start]: the
   typing environment of the text of the environment of the fork
   reads as [tenv], the parameters read as those of the opening with
   their kinds, [tenv] fits, the parameters are distinct and [tenv]
   knows none of them). *)
Definition handler_no_join_asks (St : states) (Rs : ocaml_state -> readings)
    (X : expr_readings) (Xs : ocaml_state -> expr_readings)
    (J : join_readings) {Dv : Type}
    (tv : table_view SimplifyPort.decl.Variable_.t Dv)
    (vr : Dv -> variable -> Prop) (tenv : Typing_env.t) (tr : body_trace)
    (o : lc_opening) (pp : handler_prep) : Prop :=
  let md := hp_mid pp in
  2 <= Datatypes.length (hm_use_list md)
  /\ join_flag_off_from St (hp_u18 pp)
  /\ no_extra_params_from St J (hp_lifted_epa pp) (hp_u18 pp)
  /\ no_join_asks_calls St Rs Xs J None (hp_env_at_fork pp)
       (hh_consts (hm_head md)) (th_params (bt_head tr)) (hp_u18 pp)
  /\ no_join_start Rs X Xs J tv vr (hp_env_at_fork pp)
       (th_params (bt_head tr)) tenv (lo_params o) (lo_kinds o) (hp_u18 pp).

(* THE LANDED STATEMENT AT THE DECLARED CALL OF A SECOND TRACE ON THE ARM
   OF A HANDLER THAT IS KEPT, at the states of record. Under the
   contract that the declared [compute_handler_env] answers as its
   text ([handler_env_texts], SimplifyJoinHandlerTextSpec.v) and the
   laws and the claims of the landed statement ([no_join_groups]):
   where the conditions above hold at the call of the join of the
   trace, the typing environment of the text of the environment that
   the join answered reads, at the state after the call, as an
   environment of the model that has [handler_made]. *)
Definition kept_no_join_at_trace_statement : Prop :=
  forall (starts : run_start -> Prop) (Rs : ocaml_state -> readings)
    (X : expr_readings) (Xs : ocaml_state -> expr_readings)
    (J : join_readings) (Dv Dn : Type)
    (tv : table_view SimplifyPort.decl.Variable_.t Dv)
    (vr : Dv -> variable -> Prop)
    (tnm : table_view SimplifyPort.decl.Name.t Dn) (nmr : Dn -> name -> Prop)
    (Vs : ocaml_state -> SimplifyPort.decl.Variable_.t -> variable)
    (tenv : Typing_env.t) (tr : body_trace) (o : lc_opening)
    (ht : handler_trace),
    let St := record_states starts in
    handler_env_texts ->
    no_join_groups St Rs X Xs J tv vr tnm nmr Vs ->
    kept_handler_trace_holds St tr ht ->
    handler_end_held St tr ht ->
    handler_no_join_asks St Rs X Xs J tv vr tenv tr o (ht_prep ht) ->
    exists target : Typing_env.t,
      env_reads (Rs (ht_u19 ht))
        (port_de_te Xs (ht_u19 ht) (JPd.handler_env (ht_join ht))) target
      /\ handler_made tenv (lo_params o) (lo_kinds o) target.

(* ======================================================================== *)
(* 2. The nest of the clause of [asks], with no join                        *)
(* ======================================================================== *)

(* AT THE CALL ON THE HANDLER, of a second trace [ht] on the arm of a
   handler that is kept, WHERE NO JOIN IS MADE. For the applications
   of the continuation and a metadata: the conditions on the caller
   of the landed statement ([handler_no_join_asks]); whatever
   [uses_of] says is recorded for the continuation made is those
   applications; a valuation that is [good] at the environment of an
   application has [use_good] at the environment of the outer call;
   the metadata has the given one at every continuation held at the
   outer call; and, OF EVERY ENVIRONMENT [target] THAT THE ANSWER OF
   THE JOIN READS AS, at the state after its call, AND THAT HAS
   [handler_made]: the handler reads; THE ACCUMULATOR OF THE CALL ON
   THE HANDLER READS AS [target]; no use is recorded; the terms
   inside ask ([A]); and [kept_after_handler_asks]. *)
Definition kept_handler_no_join_asks (St : states)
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
         /\ accumulator_reads (Rs (ht_u34 ht)) (ht_dacc_h ht) target
         /\ (forall k : Kc, uses_of (ht_u34 ht) (ht_dacc_h ht) k [])
         /\ A (ht_u34 ht) (ht_dacc_h ht) target metadata_h
              (th_hexpr (bt_head tr)) (lo_handler o)
         /\ kept_after_handler_asks St Rs Xs Ss Wks good uses_of kept s dacc
              tenv tr o s0 dacc0 body'' ht target metadata_h.

(* AT WHATEVER THE BODY'S [down_post] HANDS ITS CALLBACK:
   [kept_after_body_asks] with [kept_handler_no_join_asks]. *)
Definition kept_after_body_no_join_asks (St : states)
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
         kept_handler_no_join_asks St Rs X Xs J tv vr Ss Wks good uses_of
           kept reads A s dacc tenv metadata_of tr o s0 dacc0 body'' ht.

(* OF A FIRST TRACE, WHOLE: [kept_trace_asks] with
   [kept_after_body_no_join_asks]. *)
Definition kept_trace_no_join_asks (St : states)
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
       /\ kept_after_body_no_join_asks St Rs X Xs J tv vr Ss Wks good uses_of
            kept reads A s dacc tenv metadata_of tr o.

(* ======================================================================== *)
(* 3. The clause of [asks], with no join                                    *)
(* ======================================================================== *)

(* THE CLAUSE OF [asks] AT A [Let_cont] THAT IS NOT RECURSIVE, WHOSE
   HANDLER IS KEPT AND SIMPLIFIED UNDER AN ENVIRONMENT MADE WITH NO
   JOIN: [let_cont_kept_asks_clause] of
   SimplifyLetContKeptClausesSpec.v with [kept_trace_no_join_asks]
   in the place of [kept_trace_asks]. The readings of the landed
   statement that the induction does not have ([X], [J], [tv],
   [vr]) are arguments. *)
Definition let_cont_kept_no_join_asks_clause (St : states)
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
                 kept_trace_no_join_asks St Rs X Xs J tv vr Ss Wks good
                   covered uses_of kept reads A s dacc tenv metadata_of
                   (Let_cont_non_recursive k_m h_m body_m) tr).

(* ======================================================================== *)
(* 4. The statements of the clause                                          *)
(* ======================================================================== *)

(* THE CLAUSE WITH NO JOIN GIVES THE CLAUSE WITH THE ENVIRONMENT OF THE
   HANDLER SAID ([let_cont_kept_join_asks_clause],
   SimplifyLetContKeptJoinClausesSpec.v, on its side with no join),
   at the states of record, under the contract of the text of
   [compute_handler_env] and the laws and the claims of the landed
   statement. *)
Definition let_cont_kept_no_join_asks_gives_statement : Prop :=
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
    no_join_groups St Rs X Xs J tv vr tnm nmr Vs ->
    forall (s : ocaml_state) (dacc : DAt) (tenv : Typing_env.t)
      (metadata_of : Kc -> handler_metadata) (expr : FlE)
      (k_m : continuation) (h_m : continuation_handler)
      (body_m : FlambdaModel.expr),
      let_cont_kept_no_join_asks_clause St Rs X Xs J tv vr Ss Wks good
        covered uses_of kept reads A s dacc tenv metadata_of expr k_m h_m
        body_m ->
      let_cont_kept_join_asks_clause St Rs Xs Ss Wks good covered uses_of
        kept reads A s dacc tenv metadata_of expr k_m h_m body_m.

(* SO IT GIVES THE CLAUSE OF THE KEPT FORM, with the two premises more
   of [let_cont_kept_join_asks_gives_statement]: the reading of a
   continuation held follows the states, and [use_good] gives
   [good]. *)
Definition let_cont_kept_no_join_asks_gives_kept_statement : Prop :=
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
    no_join_groups St Rs X Xs J tv vr tnm nmr Vs ->
    reading_follows St (fun s => cont_of (Xs s)) ->
    (forall (tenv : Typing_env.t) (statics : static_env) (valuation : env),
       use_good tenv statics valuation -> good tenv statics valuation) ->
    forall (s : ocaml_state) (dacc : DAt) (tenv : Typing_env.t)
      (metadata_of : Kc -> handler_metadata) (expr : FlE)
      (k_m : continuation) (h_m : continuation_handler)
      (body_m : FlambdaModel.expr),
      let_cont_kept_no_join_asks_clause St Rs X Xs J tv vr Ss Wks good
        covered uses_of kept reads A s dacc tenv metadata_of expr k_m h_m
        body_m ->
      let_cont_kept_asks_clause St Rs Xs Ss Wks good covered uses_of kept
        reads A s dacc tenv metadata_of expr k_m h_m body_m.

(* THE CLAUSE WITH NO JOIN GIVES MORE OF A LARGER [A]. *)
Definition let_cont_kept_no_join_asks_monotone_statement : Prop :=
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
      let_cont_kept_no_join_asks_clause St Rs X Xs J tv vr Ss Wks good
        covered uses_of kept reads A s dacc tenv metadata_of expr k_m h_m
        body_m ->
      let_cont_kept_no_join_asks_clause St Rs X Xs J tv vr Ss Wks good
        covered uses_of kept reads A' s dacc tenv metadata_of expr k_m h_m
        body_m.
