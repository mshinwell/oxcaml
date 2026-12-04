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

(* CR mshinwell: the clause [let_cont_kept_asks_clause], with
   [kept_trace_asks] and the four definitions before it, is a nest
   over the way of the text of [simplify_let_cont]
   (Simplify_let_cont_expr.v): the call [Expr.descr], then the three
   traces of the files SimplifyLetContToBodyTraceSpec.v,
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

(* THE CLAUSE OF THE WAY DOWN OF A [Let_cont] THAT IS NOT RECURSIVE AND
   WHOSE HANDLER IS KEPT, FOR THE INDUCTION OVER A TERM
   (SimplifyExprInductionSpec.v): what such a term asks of its run on
   the way down ([let_cont_kept_asks_clause]). Definitions, and one
   statement: the clause gives more of a larger predicate for the
   terms inside ([let_cont_kept_asks_monotone_statement], proved in
   SimplifyLetContKeptClausesProofs.v). The case of the induction at
   this clause is stated in SimplifyLetContKeptDownSpec.v. THE CLAUSE
   OF [reads] of such a term is [let_cont_reads_clause] of
   SimplifyLetContClausesSpec.v, the same for the two forms.

   THE ONE CHOICE OF THE INDUCTION (SimplifyExprCorrectSpec.v) HAS
   THIS CLAUSE AS A SECOND ARM: its arm of [asks] at a [Let_cont]
   that is not recursive is [let_cont_asks_clause] of
   SimplifyLetContClausesSpec.v, of a handler that is put at its one
   use, OR this one.

   THE CLAUSE IS A NEST OVER THE CALLS OF THE PATH OF THE TEXT, as the
   clause of the other form is. THE PATH: the text of
   [simplify_let_cont] opens the binders and calls the simplifier on
   THE BODY (the first part of the walk,
   SimplifyLetContToBodyTraceSpec.v); the callback of the body reads
   the uses of the continuation, calls
   [Join_points.compute_handler_env], whose answer does NOT say "a
   single inlinable use", decides what to unbox, and calls the
   simplifier on THE HANDLER under the environment that the join and
   the decisions give (the second part on this arm,
   SimplifyLetContToKeptHandlerTraceSpec.v); the callback of the
   handler ends at the [down_to_up] given (the third part,
   SimplifyLetContToEndTraceSpec.v, which is of the two arms). The
   nest is no record of one run: it says, of EVERY trace, what holds
   where the trace ends; it does not say that there is a trace.
   - AT THE CALL ON THE BODY: [body_asks] of
     SimplifyLetContClausesSpec.v, as it is.
   - AT WHATEVER THE BODY'S [down_post] HANDS ITS CALLBACK
     ([kept_after_body_asks]), WITH THE VARIANT OF THE BODY THAT THE
     [down_post] IS OF: the four conditions of the second part of the
     walk on this arm.
   - AT THE CALL ON THE HANDLER ([kept_handler_asks]), of every second
     trace on this arm, for an environment [target]: EVERY EXIT OF
     THAT VARIANT OF THE BODY BY THE CONTINUATION OF THE [Let_cont]
     ADMITS [target] (the model's [exits_admit]: such an exit, with
     values that the handler accepts, starts the handler under
     [target]), at the property with every list of outer places kept
     ([within_all]) on both sides; [target] keeps the environment of
     the outer call ([typing_env_kept]), and what may occur in terms
     under that one may under [target]; THE ACCUMULATOR OF THE
     HANDLER'S CALL READS AS [target], which fits; no use is
     recorded; and the pre-condition of the handler under [target].
   - AT WHATEVER THE HANDLER'S [down_post] HANDS ITS CALLBACK
     ([kept_after_handler_asks]): the two conditions of the third
     part of the walk.
   - AT THE CALL OF THE [down_to_up] ([kept_end_asks]), of every third
     trace: as [end_asks] of the other form, but THE DATA of the
     [Let_cont] are asked around the one variant of the body, and
     around the variants of the handler of which the simplified
     handler has the data.

   WHAT DIFFERS FROM THE CLAUSE OF THE OTHER FORM.
   - The fourth condition is [not_single_inlinable_at] (the join's
     answer does not say "a single inlinable use"), and ONE MORE IS
     ASKED OF THE FIRST TRACE ([kept_trace_asks]): the handler is not
     an exception handler. AN EXCEPTION HANDLER THAT IS KEPT IS NOT
     COVERED.
   - NOTHING IS ASKED OF THE NUMBER OF THE USES of the continuation
     in the body, and no environment of one use is named: in the
     place of "the environment is made of the one use" ([use_made]),
     the clause asks [exits_admit] of the body's exits, for every
     list of outer places.
   - The variant of the body is named ([down_post_at] of
     SimplifyLetContRecursiveClausesSpec.v), because [exits_admit]
     is of one term: who discharges the clause has the exits of that
     variant, and the data at the end are asked around it.

   WHAT THE CLAUSE TAKES AND DOES NOT SHOW. Each is asked of the calls
   of the run from the outer state; none is shown of a run of the
   compiler here:
   - the eight conditions that select the branch: the replay answers
     [Still_recording]; the handler is not an exception handler; not
     lifting out of a continuation, the uses are recorded, the sort
     is [Normal_or_exn], the join's answer does not say "a single
     inlinable use"; no lifted continuation, no specialization. A run
     of another branch is left out;
   - NO USE IS RECORDED AT THE OUTER CALL for a continuation held
     there: a condition on the caller;
   - the two claims on declared constructors of the second part;
   - THE ENVIRONMENT OF THE HANDLER, A CONDITION TO BE DISCHARGED:
     that the accumulator of the handler's call reads as an
     environment that every exit of the body by the continuation
     admits. The model has a rule that gives [exits_admit] at the
     target of a join of the environments of the applications
     recorded, under its premises on the exits of the body, on the
     uses and on the join ([joined_exits_admit],
     FlambdaModelJoinExitsSpec.v). NOTHING HERE APPLIES IT, and
     nothing here says what the declared
     [Join_points.compute_handler_env] answers. And between the
     join's answer and the handler's call the text calls
     [Unbox_continuation_params.make_decisions], which answers the
     environment of the handler: nothing here says what that call
     does;
   - every reading of the model in the nest, and THE DATA OF THE
     [Let_cont] at the end.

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
  Num_occurrences Or_unknown Simplified_expr Simplify_common.
From SimplifyPortAgainstModel Require Import FlambdaModelExitsSpec.
From SimplifyPortAgainstModel Require Import SimplifyExprStateLawsSpec
  SimplifyExprInductionSpec.
From SimplifyPortAgainstModel Require Import SimplifyLetContToBodyTraceSpec
  SimplifyLetContToHandlerTraceSpec SimplifyLetContToKeptHandlerTraceSpec
  SimplifyLetContToEndTraceSpec SimplifyLetContClausesSpec
  SimplifyLetContRecursiveClausesSpec.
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
(* 1. The nest of the clause of [asks]                                      *)
(* ======================================================================== *)

(* AT THE CALL OF THE [down_to_up], of a third trace [et]: after the
   body handed [s0], [dacc0], [se0], its [down_post] being of the
   variant [body''], and the handler, simplified under [target],
   handed [s3], [dacc3], [se3]. As [end_asks] of
   SimplifyLetContClausesSpec.v, but THE DATA are asked around the
   one variant [body''] of the body, and around the variants of the
   handler of which the simplified handler has the data. *)
Definition kept_end_asks (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings)
    (Ss : ocaml_state -> switch_readings) (Wks : ocaml_state -> in_work)
    (good : good_type) (uses_of : uses_of_type) (kept : kept_type)
    (s : ocaml_state) (dacc : DAt) (tenv : Typing_env.t) (o : lc_opening)
    (s0 : ocaml_state) (dacc0 : DAt) (body'' : FlambdaModel.expr)
    (target : Typing_env.t) (s3 : ocaml_state) (dacc3 : DAt) (se3 : SEt)
    (et : end_trace) : Prop :=
  let e := trace_end_handed et in
  ok St (hd_s e)
  /\ stays St s3 (hd_s e)
  /\ held St (hd_s e) (hd_dacc e, hd_se e)
  /\ (forall (k : Kc) (us_b us_h : uses_type),
        held St s k ->
        uses_of s0 dacc0 k us_b ->
        uses_of s3 dacc3 k us_h ->
        uses_of (hd_s e) (hd_dacc e) k (us_b ++ us_h))
  /\ kept s dacc (hd_s e) (hd_dacc e)
  /\ forall handler'' : FlambdaModel.expr,
       variant (lo_handler o) handler'' ->
       term_data (Rs s3) (Xs s3) (Ss s3) (Wks s3) good handler'' target se3 ->
       term_data (Rs (hd_s e)) (Xs (hd_s e)) (Ss (hd_s e)) (Wks (hd_s e))
         good (lo_term o handler'' body'') tenv (hd_se e).

(* AT WHATEVER THE HANDLER'S [down_post] HANDS ITS CALLBACK, after a
   first trace [tr] and a second trace [ht] on the arm of a handler
   that is kept: the two conditions of the third part of the walk, at
   the fuel of the first trace; and [kept_end_asks] of every third
   trace from there. *)
Definition kept_after_handler_asks (St : states)
    (Rs : ocaml_state -> readings) (Xs : ocaml_state -> expr_readings)
    (Ss : ocaml_state -> switch_readings) (Wks : ocaml_state -> in_work)
    (good : good_type) (uses_of : uses_of_type) (kept : kept_type)
    (s : ocaml_state) (dacc : DAt) (tenv : Typing_env.t) (tr : body_trace)
    (o : lc_opening) (s0 : ocaml_state) (dacc0 : DAt)
    (body'' : FlambdaModel.expr) (ht : handler_trace) (target : Typing_env.t)
    (metadata_h : Kc -> handler_metadata) : Prop :=
  let n := th_n (bt_head tr) in
  forall (s3 : ocaml_state) (dacc3 : DAt) (se3 : SEt),
    ok St s3 ->
    stays St (ht_u34 ht) s3 ->
    down_post St Rs Xs Ss Wks good uses_of kept
      (handler_world target o metadata_h) (ht_u34 ht) (ht_dacc_h ht)
      (th_hexpr (bt_head tr)) s3 dacc3 se3 ->
    no_lifted_at tr ht n dacc3 se3 s3
    /\ not_specializing_at tr ht n dacc3 se3 s3
    /\ forall et : end_trace,
         end_head_from (em_head (et_mid et)) n dacc3 se3 s3 ->
         end_trace_holds tr ht et ->
         kept_end_asks St Rs Xs Ss Wks good uses_of kept s dacc tenv o s0
           dacc0 body'' target s3 dacc3 se3 et.

(* AT THE CALL ON THE HANDLER, of a second trace [ht] on the arm of a
   handler that is kept, after the body handed [s0], [dacc0], its
   [down_post] being of the variant [body'']. For an environment
   [target] and a metadata: EVERY EXIT OF [body''] BY THE CONTINUATION
   OF THE OPENING ADMITS [target] for a handler with the parameters
   and the metadata of the opening, at the property with every list
   of outer places kept, on both sides ([exits_admit] of
   FlambdaModelExitsSpec.v); [target] keeps the environment of the
   outer call, and what may occur in terms under that one may under
   [target]; the handler reads; THE ACCUMULATOR OF THE CALL READS AS
   [target], which fits; no use is recorded; the terms inside ask
   ([A]) under a metadata that has the given one at every
   continuation held at the outer call; and
   [kept_after_handler_asks]. *)
Definition kept_handler_asks (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings)
    (Ss : ocaml_state -> switch_readings) (Wks : ocaml_state -> in_work)
    (good : good_type) (uses_of : uses_of_type) (kept : kept_type)
    (reads : reads_type) (A : asks_type) (s : ocaml_state) (dacc : DAt)
    (tenv : Typing_env.t) (metadata_of : Kc -> handler_metadata)
    (tr : body_trace) (o : lc_opening) (s0 : ocaml_state) (dacc0 : DAt)
    (body'' : FlambdaModel.expr) (ht : handler_trace) : Prop :=
  exists (target : Typing_env.t) (metadata_h : Kc -> handler_metadata),
    (forall outers : list (Typing_env.t * env),
       outers_known tenv outers ->
       exits_admit (within_all good outers) (within_all good outers) tenv
         body'' (lo_k o) (lo_params o) (lo_metadata o) target)
    /\ typing_env_kept tenv target
    /\ (forall sm : simple,
          Typing_env.mem_simple (Some FlambdaBindingTime.Name_mode.normal)
            tenv sm
          = true ->
          Typing_env.mem_simple (Some FlambdaBindingTime.Name_mode.normal)
            target sm
          = true)
    /\ reads (ht_u34 ht) (th_hexpr (bt_head tr)) (lo_handler o)
    /\ accumulator_reads (Rs (ht_u34 ht)) (ht_dacc_h ht) target
    /\ typing_env_fits target
    /\ (forall k : Kc, uses_of (ht_u34 ht) (ht_dacc_h ht) k [])
    /\ A (ht_u34 ht) (ht_dacc_h ht) target metadata_h
         (th_hexpr (bt_head tr)) (lo_handler o)
    /\ (forall k : Kc, held St s k -> metadata_h k = metadata_of k)
    /\ kept_after_handler_asks St Rs Xs Ss Wks good uses_of kept s dacc tenv
         tr o s0 dacc0 body'' ht target metadata_h.

(* AT WHATEVER THE BODY'S [down_post] HANDS ITS CALLBACK, after a first
   trace [tr], with the variant [body''] of the body that the
   [down_post] is of ([down_post_at] of
   SimplifyLetContRecursiveClausesSpec.v): the four conditions of the
   second part of the walk on the arm of a handler that is kept, at
   the fuel of the first trace; and [kept_handler_asks] of every
   second trace on that arm from there. *)
Definition kept_after_body_asks (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings)
    (Ss : ocaml_state -> switch_readings) (Wks : ocaml_state -> in_work)
    (good : good_type) (uses_of : uses_of_type) (kept : kept_type)
    (reads : reads_type) (A : asks_type) (s : ocaml_state) (dacc : DAt)
    (tenv : Typing_env.t) (metadata_of : Kc -> handler_metadata)
    (tr : body_trace) (o : lc_opening) : Prop :=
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
         kept_handler_asks St Rs Xs Ss Wks good uses_of kept reads A s dacc
           tenv metadata_of tr o s0 dacc0 body'' ht.

(* OF A FIRST TRACE, WHOLE: the two claims on declared constructors of
   the second part of the walk; the handler of the trace is not an
   exception handler; and, for some opening, [body_asks]
   (SimplifyLetContClausesSpec.v) and [kept_after_body_asks]. *)
Definition kept_trace_asks (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings)
    (Ss : ocaml_state -> switch_readings) (Wks : ocaml_state -> in_work)
    (good : good_type) (covered : FlambdaModel.expr -> Prop)
    (uses_of : uses_of_type) (kept : kept_type) (reads : reads_type)
    (A : asks_type) (s : ocaml_state) (dacc : DAt) (tenv : Typing_env.t)
    (metadata_of : Kc -> handler_metadata) (e_m : FlambdaModel.expr)
    (tr : body_trace) : Prop :=
  create_answers_record tr
  /\ create_non_recursive_answers_constructor tr
  /\ th_is_exn (bt_head tr) = false
  /\ exists o : lc_opening,
       body_asks St Rs Xs covered uses_of reads A s tenv metadata_of e_m tr o
       /\ kept_after_body_asks St Rs Xs Ss Wks good uses_of kept reads A s
            dacc tenv metadata_of tr o.

(* ======================================================================== *)
(* 2. The clause of [asks]                                                  *)
(* ======================================================================== *)

(* THE CLAUSE OF [asks] AT A [Let_cont] THAT IS NOT RECURSIVE AND WHOSE
   HANDLER IS KEPT; [A] is what the terms inside ask. It is
   [let_cont_asks_clause] of SimplifyLetContClausesSpec.v with
   [kept_trace_asks] in the place of [trace_asks]. *)
Definition let_cont_kept_asks_clause (St : states)
    (Rs : ocaml_state -> readings) (Xs : ocaml_state -> expr_readings)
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
                 kept_trace_asks St Rs Xs Ss Wks good covered uses_of kept
                   reads A s dacc tenv metadata_of
                   (Let_cont_non_recursive k_m h_m body_m) tr).

(* THE CLAUSE GIVES MORE OF A LARGER [A]: [A] occurs in it at the body and at
   the handler only, and only positively, not in an implication antecedent. *)
Definition let_cont_kept_asks_monotone_statement : Prop :=
  forall (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings)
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
      let_cont_kept_asks_clause St Rs Xs Ss Wks good covered uses_of kept
        reads A s dacc tenv metadata_of expr k_m h_m body_m ->
      let_cont_kept_asks_clause St Rs Xs Ss Wks good covered uses_of kept
        reads A' s dacc tenv metadata_of expr k_m h_m body_m.
