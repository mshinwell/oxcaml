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

(* CR mshinwell: the clause [let_cont_kept_exn_asks_clause], with
   [kept_exn_trace_asks] and the three definitions of the nest before
   it ([kept_exn_after_handler_asks], [kept_exn_handler_asks],
   [kept_exn_after_body_asks]), is a nest over the way of the text of
   [simplify_let_cont] (Simplify_let_cont_expr.v): the call
   [Expr.descr], then the three traces of the files
   SimplifyLetContToBodyTraceSpec.v,
   SimplifyLetContToKeptExnHandlerTraceSpec.v and
   SimplifyLetContToEndExnTraceSpec.v, taken by name, in the order of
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
   WHOSE HANDLER IS AN EXCEPTION HANDLER THAT IS KEPT AND STAYS ONE.
   Definitions and one statement; the proof is in
   SimplifyLetContKeptExnClausesProofs.v. The case of the way down
   at this clause is stated in SimplifyLetContKeptExnDownSpec.v.

   WHY. The clause of the kept form ([let_cont_kept_asks_clause],
   SimplifyLetContKeptClausesSpec.v) has "the handler of the trace is
   not an exception handler" among its conditions, and its second and
   third traces are of that arm. Where the handler is an exception
   handler that is kept, the text takes one of two other arms
   (SimplifyLetContToKeptExnHandlerTraceSpec.v says them). THIS
   CLAUSE IS OF THE ARM WHERE THE HANDLER STAYS AN EXCEPTION HANDLER:
   the join's answer says that the continuation escapes. THE ARM
   WHERE THE HANDLER IS DEMOTED HAS NO CLAUSE HERE.

   THE CLAUSE IS THE KEPT CLAUSE, word for word, with exactly these
   changes:
   - the handler of the first trace IS an exception handler;
   - one condition more after the body: the continuation escapes
     ([escapes_at]);
   - the second trace is that of this arm
     ([kept_exn_handler_trace_holds]);
   - the two conditions of the third part and the third trace are
     those of this arm (SimplifyLetContToEndExnTraceSpec.v).
   What is asked at the call on the handler and at the end is what
   the kept clause asks there; [kept_end_asks] is taken by its name.

   WHEN THE CONTINUATION ESCAPES, by the text: where some use of it
   has the kind [Non_inlinable] with "escaping" true (Join_points.v,
   528 to 536). The text records such a use for the exception
   continuation of an [Apply] (Simplify_apply_expr.v, 1190 to 1200),
   and for an [Apply_cont] to it whose trap action raises with a
   trace, where debugging information is generated
   (Simplify_common.v, [apply_cont_use_kind], from 445).

   WHICH EXITS THE CLAUSE TAKES. The model's execution does not look
   at the flag of an exception handler (FlambdaModel.v), and its
   rules of a [Let_cont] whose handler is kept are of every handler.
   So the clause asks, as the kept clause does, [exits_admit] of
   EVERY exit of the body by the continuation at the environment of
   the handler; and the case takes the exits of the body by a
   continuation as the body's [down_post] has them, shown of the
   uses recorded. Such an exit is a raise that the handler gets: of
   a call whose exception continuation it is, or of an [Apply_cont]
   to it. NOTHING HERE SAYS WHICH CASE OF THE INDUCTION SHOWS THE
   EXITS OF AN [Apply] BY ITS EXCEPTION CONTINUATION OR OF AN
   [Apply_cont] THAT RAISES: that is of the clauses of those terms.

   NO COUNT IS GIVEN IN THIS FILE. A count exists, by a test outside
   this tree (on the standard library and the tests at the default
   flags: the exception handlers that are kept, and, of those with
   one use, whether the use escapes). IT WAS MADE WITH THE BINARY
   JOIN, which the default flags run and which the model has not,
   AND ITS NUMBERS ARE NOT GIVEN HERE. A count of runs says how many
   kept exception handlers those runs met; it shows no premise of a
   statement of this file.

   WHAT STAYS ASKED OF THE RUN, AND IS SHOWN BY NOTHING HERE: all that
   the kept clause asks (the head of SimplifyLetContKeptClausesSpec.v
   says it in full): the conditions that select the branch, nine
   here (the eight of the kept clause, with "the handler is an
   exception handler" in the place of "is not one", and that the
   continuation escapes); [exits_admit] at the environment of the
   handler; that the accumulator of the handler's call reads as that
   environment, which keeps the environment of the outer call; every
   reading; and THE DATA AT THE END, at the [in_work] given.
   OF THE ENVIRONMENT OF THE HANDLER ON THIS ARM: the text unboxes
   nothing, so between the join's answer and the handler's call it
   calls [DE.with_code_age_relation] and
   [DE.bump_current_level_scope] on the environment of that answer
   and no other function; nothing here says what those calls do.
   OF THE DATA: the two forms of data of a [Let_cont] that is not
   recursive that this tree has (SimplifyLetContUpClausesSpec.v,
   SimplifyLetContKeptUpClausesSpec.v) are each of a handler that is
   no exception handler. THESE FILES PROVIDE NO EXCEPTION-HANDLER
   FORM OF DATA OR DISCHARGE OF WHAT THE CLAUSE ASKS AT THE END FOR
   THIS FORM. A form of data of an exception handler is owed with
   the way up.

   REACH IS NOT GAINED BY THIS FILE. IT IS THE [Let_cont]'S OWN CASE
   OF THE WAY DOWN, and these are owed before a term with such a
   handler is had:
   - AN EXCEPTION HANDLER IS INSTALLED BY AN [Apply_cont] WITH A TRAP
     ACTION (Push) and left by one with a trap action (Pop)
     (FlambdaModel.v, [trap_action]). The clause of the way up of an
     [Apply_cont] of the one choice of the induction
     (SimplifyExprCorrectSpec.v, [asks_up_apply_cont]) asks that the
     [Apply_cont] has no trap action. So a term in which the handler
     is installed is outside that choice whatever this clause says:
     REACH FOR THESE HANDLERS COMES ONLY WHEN THE WAY UP OF AN
     [Apply_cont] TAKES A TRAP ACTION;
   - the exits of an [Apply] by its exception continuation are to be
     shown by the case of an [Apply];
   - the way up of a [Let_cont] whose handler is an exception handler
     has no statement here: the text there reads the first parameter
     as the exception bucket, gives it to the decision on the
     parameters, and enters the handler with no test of what it is
     (Simplify_let_cont_expr.v, 984 to 991 and 1068 to 1070); and
     the form of data said above.
   THE ARM WHERE THE HANDLER IS DEMOTED has a trace
   (SimplifyLetContToKeptExnHandlerTraceSpec.v) and no clause.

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
  SimplifyLetContRecursiveClausesSpec SimplifyLetContKeptClausesSpec
  SimplifyLetContToKeptExnHandlerTraceSpec SimplifyLetContToEndExnTraceSpec.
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

(* AT WHATEVER THE HANDLER'S [down_post] HANDS ITS CALLBACK, after a
   first trace [tr] and a second trace [ht] on the arm of an exception
   handler that is kept and stays one: the two conditions of the
   third part of the walk on that arm, at the fuel of the first
   trace; and [kept_end_asks] (SimplifyLetContKeptClausesSpec.v) of
   every third trace on that arm from there. It is
   [kept_after_handler_asks] of that file with the two conditions and
   the third trace of SimplifyLetContToEndExnTraceSpec.v. *)
Definition kept_exn_after_handler_asks (St : states)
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
    no_lifted_at_exn tr ht n dacc3 se3 s3
    /\ not_specializing_at_exn tr ht n dacc3 se3 s3
    /\ forall et : end_trace,
         end_head_from (em_head (et_mid et)) n dacc3 se3 s3 ->
         end_trace_holds_exn tr ht et ->
         kept_end_asks St Rs Xs Ss Wks good uses_of kept s dacc tenv o s0
           dacc0 body'' target s3 dacc3 se3 et.

(* AT THE CALL ON THE HANDLER, of a second trace [ht] on the arm of an
   exception handler that is kept and stays one, after the body
   handed [s0], [dacc0], its [down_post] being of the variant
   [body'']: [kept_handler_asks] of SimplifyLetContKeptClausesSpec.v
   with [kept_exn_after_handler_asks]. For an environment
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
   [kept_exn_after_handler_asks]. *)
Definition kept_exn_handler_asks (St : states)
    (Rs : ocaml_state -> readings) (Xs : ocaml_state -> expr_readings)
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
    /\ kept_exn_after_handler_asks St Rs Xs Ss Wks good uses_of kept s dacc
         tenv tr o s0 dacc0 body'' ht target metadata_h.

(* AT WHATEVER THE BODY'S [down_post] HANDS ITS CALLBACK, after a first
   trace [tr], with the variant [body''] of the body that the
   [down_post] is of ([down_post_at] of
   SimplifyLetContRecursiveClausesSpec.v): the five conditions of the
   second part of the walk on the arm of an exception handler that is
   kept and stays one (the four of the kept form, and THE
   CONTINUATION ESCAPES, [escapes_at]), at the fuel of the first
   trace; and [kept_exn_handler_asks] of every second trace on that
   arm from there. *)
Definition kept_exn_after_body_asks (St : states)
    (Rs : ocaml_state -> readings) (Xs : ocaml_state -> expr_readings)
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
    /\ escapes_at tr n dacc0 se0 s0
    /\ forall ht : handler_trace,
         head_from (hm_head (hp_mid (ht_prep ht))) n dacc0 se0 s0 ->
         kept_exn_handler_trace_holds St tr ht ->
         handler_end_held St tr ht ->
         kept_exn_handler_asks St Rs Xs Ss Wks good uses_of kept reads A s
           dacc tenv metadata_of tr o s0 dacc0 body'' ht.

(* OF A FIRST TRACE, WHOLE: the two claims on declared constructors of
   the second part of the walk; THE HANDLER OF THE TRACE IS AN
   EXCEPTION HANDLER; and, for some opening, [body_asks]
   (SimplifyLetContClausesSpec.v) and [kept_exn_after_body_asks]. *)
Definition kept_exn_trace_asks (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings)
    (Ss : ocaml_state -> switch_readings) (Wks : ocaml_state -> in_work)
    (good : good_type) (covered : FlambdaModel.expr -> Prop)
    (uses_of : uses_of_type) (kept : kept_type) (reads : reads_type)
    (A : asks_type) (s : ocaml_state) (dacc : DAt) (tenv : Typing_env.t)
    (metadata_of : Kc -> handler_metadata) (e_m : FlambdaModel.expr)
    (tr : body_trace) : Prop :=
  create_answers_record tr
  /\ create_non_recursive_answers_constructor tr
  /\ th_is_exn (bt_head tr) = true
  /\ exists o : lc_opening,
       body_asks St Rs Xs covered uses_of reads A s tenv metadata_of e_m tr o
       /\ kept_exn_after_body_asks St Rs Xs Ss Wks good uses_of kept reads A
            s dacc tenv metadata_of tr o.

(* ======================================================================== *)
(* 2. The clause of [asks]                                                  *)
(* ======================================================================== *)

(* THE CLAUSE OF [asks] AT A [Let_cont] THAT IS NOT RECURSIVE AND WHOSE
   HANDLER IS AN EXCEPTION HANDLER THAT IS KEPT AND STAYS ONE; [A] is
   what the terms inside ask. It is [let_cont_kept_asks_clause] of
   SimplifyLetContKeptClausesSpec.v with [kept_exn_trace_asks] in the
   place of [kept_trace_asks]. *)
Definition let_cont_kept_exn_asks_clause (St : states)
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
                 kept_exn_trace_asks St Rs Xs Ss Wks good covered uses_of
                   kept reads A s dacc tenv metadata_of
                   (Let_cont_non_recursive k_m h_m body_m) tr).

(* THE CLAUSE GIVES MORE OF A LARGER [A]: [A] occurs in it at the body and at
   the handler only, and only positively, not in an implication antecedent. *)
Definition let_cont_kept_exn_asks_monotone_statement : Prop :=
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
      let_cont_kept_exn_asks_clause St Rs Xs Ss Wks good covered uses_of
        kept reads A s dacc tenv metadata_of expr k_m h_m body_m ->
      let_cont_kept_exn_asks_clause St Rs Xs Ss Wks good covered uses_of
        kept reads A' s dacc tenv metadata_of expr k_m h_m body_m.
