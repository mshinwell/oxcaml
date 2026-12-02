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

(* THE TWO WAYS OF A [Let_cont] THAT IS NOT RECURSIVE, AT THE ONE
   CHOICE OF THE INDUCTION OVER A TERM (SimplifyExprCorrectSpec.v),
   WHICH HAS THREE FORMS OF SUCH A [Let_cont]: the handler put at
   its one use, the handler kept, and the handler kept with extra
   parameters. The premises [correct_down_case] and
   [correct_up_case] at [is_let_cont], from two theorems of the
   case: [let_cont_extra_both_down]
   (SimplifyLetContKeptExtraDownProofs.v), for the inlined form or
   the kept form with extra parameters, which the kept form gives
   ([let_cont_kept_asks_gives_extra],
   SimplifyLetContKeptExtraClausesProofs.v); and [let_cont_three_up]
   (SimplifyLetContThreeUpProofs.v). The statements only; the
   proofs are in SimplifyLetContCorrectProofs.v.

   WHAT THE CHOICE GIVES: at a [Let_cont] that is not recursive its
   arm of [reads] is [let_cont_reads_clause]; its arm of [asks] is
   the clause of the inlined form OR the clause of the kept form OR
   the clause of the kept form with extra parameters
   ([let_cont_asks_clause], [let_cont_kept_asks_clause],
   [let_cont_kept_extra_asks_clause]); its arm of [asks_up] is the
   clause of the inlined form together with the clause of a kept
   [Let_cont] with or without extra parameters
   ([let_cont_asks_up_clause],
   [let_cont_kept_or_extra_asks_up_clause] of
   SimplifyLetContKeptOrExtraUpClausesSpec.v); and its data of such
   a [Let_cont] are [let_cont_data_of], [let_cont_kept_data_of] or
   [let_cont_kept_extra_data_of]. So the premises of the two
   theorems on [reads], [asks], [asks_up] and the data hold at the
   choice; and the premise [answers_ok_gives_kept] of the way up
   holds of [the_answers_ok] ([the_answers_ok_gives_kept],
   SimplifyLetContKeptAnswersProofs.v).

   WHAT THE TWO STATEMENTS STILL TAKE, the other premises of the two
   theorems:
   - of the way down: a continuation held at a state reads, at every
     state that comes after it, as it reads there
     ([reading_follows], of the states of record and the reading
     [cont_of]); [use_good] gives [good]; A CLAIM, ASSUMED, of the
     text ([let_cont_text]); THREE KEEPINGS, ASSUMED
     ([enter_flow_keeps], [lifting_fold_keeps]; and
     [lifting_types_keep], which the kept form with extra parameters
     takes);
   - of the way up: FOUR CLAIMS, ASSUMED: the one field of the landed
     group [simplified_eliminator] ([match_t_parts],
     SimplifyExprFormsSpec.v), at the readings of every state;
     [let_cont_eliminators], which is two; and
     [rebuild_let_cont_text].

   WHAT THE CLAUSES ASK AND NOTHING SHOWS. The whole is the six
   definitions, and the heads of their files:
   [let_cont_asks_clause] (SimplifyLetContClausesSpec.v) and
   [let_cont_asks_up_clause] (SimplifyLetContUpClausesSpec.v), the
   inlined form; [let_cont_kept_asks_clause]
   (SimplifyLetContKeptClausesSpec.v) and
   [let_cont_kept_asks_up_clause]
   (SimplifyLetContKeptUpClausesSpec.v), the kept form;
   [let_cont_kept_extra_asks_clause]
   (SimplifyLetContKeptExtraClausesSpec.v) and
   [let_cont_kept_extra_asks_up_clause]
   (SimplifyLetContKeptExtraUpClausesSpec.v), the kept form with
   extra parameters. HERE: each clause WHOLE AT ITS FIRST LEVEL, where
   a predicate that it names is named and not described; then PARTS
   of what the predicates named ask, under the words "among what",
   which are not the whole.

   ON THE WAY DOWN, each of the three clauses is two parts (whole):
   - NO USE AT THE OUTER CALL: whatever [uses_of] says is recorded,
     at the state and in the accumulator of the outer call, for a
     continuation held at that state, is no use;
   - from every state with [ok] that comes after the state of the
     outer call and holds the expression, where [Expr.descr] returns
     a [Let_cont] that is not recursive, at the state after it, for
     every [down_to_up] and every fuel: [still_recording_from]; and,
     of every first trace at that fuel, from that state, on that
     [Let_cont], with [trace_holds] and [trace_end_held]:
     [trace_asks] (the inlined form), [kept_trace_asks] (the kept
     form) or [kept_extra_trace_asks] (the form with extra
     parameters).
   [trace_asks] is four parts (whole): [create_answers_record];
   [create_non_recursive_answers_constructor]; and, of some opening
   ([lc_opening]), [body_asks] and [after_body_asks].
   [kept_trace_asks] is five parts (whole): the same two;
   [th_is_exn] of the head of the trace is [false]; and, of some
   opening, [body_asks] and [kept_after_body_asks].
   [kept_extra_trace_asks] is [kept_trace_asks] with
   [kept_extra_after_body_asks] in the place of
   [kept_after_body_asks] (whole).
   AMONG WHAT THOSE PREDICATES ASK ON THE WAY DOWN (parts; the whole
   is the definitions):
   - CONDITIONS THAT SELECT THE BRANCH, each of a declared call where
     it returns: [still_recording_from] (above); in
     [after_body_asks], [kept_after_body_asks] and
     [kept_extra_after_body_asks], [not_lifting_at],
     [uses_recorded_at], [sort_normal_at], and [single_inlinable_at]
     (the first) or [not_single_inlinable_at] (the two others); in
     [after_handler_asks] and [kept_after_handler_asks],
     [no_lifted_at] and [not_specializing_at]. A run of another
     branch is not covered;
   - TWO CLAIMS ON DECLARED CONSTRUCTORS: [create_answers_record] and
     [create_non_recursive_answers_constructor] (above);
   - THE HANDLER IS NOT AN EXCEPTION HANDLER, in the two kept forms
     ([th_is_exn], above);
   - CONDITIONS OF THE CLASS OF TERMS, among what [body_asks] asks:
     the parameters of the opening have no repeat ([NoDup]); the
     body and the handler's term of the opening are covered; code
     is closed in every variant of the body ([code_closed]); every
     variable that is free in a handler with the parameters and the
     metadata of the opening and, for its term, a variant of the
     handler's term of the opening, may occur in terms under the
     environment of the outer call ([in_scope_in_terms]); and that
     environment is well formed ([typing_env_well_formed]);
   - THE ENVIRONMENT OF THE HANDLER. Among what [handler_asks] asks
     (the inlined form), of some use (an environment and
     arguments), some environment of the handler and some metadata:
     whatever [uses_of] says is recorded for the continuation made,
     at the state and in the accumulator that the body handed, is
     that one use; the environment of the use knows no parameter of
     the opening, at any name mode; [use_made], at [good], of the
     environment of the use, the parameters and the kinds of the
     opening, the arguments of the use and the environment of the
     handler; [accumulator_reads] of the accumulator of the call on
     the handler and that environment; and [typing_env_fits] of it.
     Among what [kept_handler_asks] asks (the kept form), of some
     environment of the handler and some metadata: for every list
     of outer places with [outers_known] under the environment of
     the outer call, [exits_admit], at [within_all] of [good] and
     the list on both sides, of the environment of the outer call,
     the variant of the body that the body's [down_post] is of, the
     continuation, the parameters and the metadata of the opening,
     and the environment of the handler; [typing_env_kept] from the
     environment of the outer call to it; every simple that may
     occur in terms under the environment of the outer call may
     under it; [accumulator_reads] of the accumulator of the call on
     the handler and it; and [typing_env_fits] of it.
     [kept_extra_handler_asks] (the form with extra parameters) is
     [kept_handler_asks] but for the first of its parts (whole): of
     some extra parameters and what may be passed for them also, in
     the place of [exits_admit] it asks [exits_admit_masked], with
     the same arguments, those two, and a variant of the handler's
     term of the opening, of every such variant.

   ON THE WAY UP, each of the three clauses, of a state, an
   accumulator, an environment (below: the environment of the
   [Let_cont]) and a simplified expression, is two parts (whole):
   - CODE IS CLOSED IN THE BODY ([code_closed]);
   - for every parts that the simplified expression reads as
     ([se_parts]) that are, in front of a rest,
     [one_inlinable_handler] (the inlined form) or
     [one_kept_handler] (the two kept forms); every simplified
     expression that reads as that rest with the three other parts;
     every environment of the handler; every answers, names and
     fuel; and whatever [handler_station] has the first calls
     return; SUPPOSING: the continuation of the handler reads as the
     continuation of the term ([cont_of]); [term_data], at the state
     of the outer call, of the body under the environment of the
     [Let_cont] at the expression of the rest, and of the handler's
     term under the environment of the handler at the simplified
     handler; [answers_of] of the accumulator, the environment of
     the [Let_cont] and the answers; [answers_ok] of the [Let_cont]
     and the answers; [acc_ok] of the accumulator; and [uacc_names]
     of the accumulator and the names. THE KEPT FORM SUPPOSES ONE
     THING MORE, AND DOES NOT ASK IT: [exits_admit], at [good] on both
     sides, of the environment of the [Let_cont], the body, the
     continuation, the parameters and the metadata of the handler,
     and the environment of the handler. WITH EXTRA PARAMETERS
     NOTHING IS SUPPOSED OF THE EXITS. Then: in the inlined form,
     [up_handler_asks] at [answers_inside] of the continuation, the
     handler and the answers; in the kept form,
     [up_kept_handler_asks] at the answers; with extra parameters,
     [up_kept_extra_handler_asks] at the answers.
   AMONG WHAT THOSE PREDICATES ASK ON THE WAY UP (parts; the whole is
   the definitions):
   - THE TWO TERMS INSIDE ARE COVERED: the handler's term (in
     [up_handler_asks], [up_kept_handler_asks] and
     [up_kept_extra_handler_asks]) and the body (in [up_body_asks],
     [up_kept_body_asks] and [up_kept_extra_body_asks]);
   - CONDITIONS THAT SELECT THE BRANCH, each of declared calls where
     they return: [count_zero_at] (the inlined form, in
     [up_body_asks]); [handler_stays_at] (the two kept forms, in
     [up_kept_handler_asks] and [up_kept_extra_handler_asks]) and
     [let_cont_made_at] (the two kept forms, in [up_kept_body_asks]
     and [up_kept_extra_body_asks]). A run of another branch is not
     covered;
   - [answers_ok] of the handler's term and of the body, under these
     answers: in the inlined form, [answers_inside] at both; in the
     kept form, the answers given at the handler's term and, at the
     body, [answers_kept_inside] at some mask; with extra
     parameters, the answers given at the handler's term and, at
     the body, [answers_masked_inside] at some two masks, places
     and what may be passed;
   - WITH EXTRA PARAMETERS, among what [up_kept_extra_body_asks]
     asks, four parts that [up_kept_body_asks] has not, of some two
     masks, places, extra parameters, what may be passed for them
     and an environment: [exits_admit_masked], at [good] on both
     sides, of the environment of the [Let_cont], the body, the
     continuation, the parameters, the metadata and the term of the
     handler, the extra parameters, what may be passed and that
     environment; [answers_stable] of the parameters then the extra
     parameters, and the answers given; [places_fit] of the places,
     the number of the parameters that the first mask keeps and the
     number of the extra parameters that the second mask keeps; and
     no extra parameter is a parameter.
   NOT COVERED BY ANY OF THE THREE FORMS: among others, a kept
   handler that is an exception handler.

   A THIRD STATEMENT ([let_cont_answers_ok_inside_statement]), FOR
   THE PART ON [answers_ok] IN THE INLINED FORM, at this choice,
   where [answers_ok] is [the_answers_ok]. [the_answers_ok] of the
   [Let_cont] under some answers gives [the_answers_ok] of the
   handler's term and [the_answers_ok] of the body, each under
   [answers_inside] of the continuation, the handler and those
   answers, UNDER THREE CONDITIONS ON THE TERM: no variable of a list
   that the handler's term or the body binds is free in the handler;
   the code of the handler's term is closed; no continuation that the
   handler's term or the body binds is free in the handler's term.
   They are facts of the term alone; nothing here shows them of a
   term. The first is for the second part of [the_answers_ok] (the
   answers are stable at every list of variables that the term
   binds); the last two are for its third part (the answers avoid
   every continuation that the term binds). From the landed
   [answers_through_fail_any_statement],
   [answers_through_stable_statement] and
   [answers_through_avoid_statement] (FlambdaModelExitsSpec.v).

   This file follows no file of the compiler. *)

From Stdlib Require Import List.
From OxCamlFlambda2 Require FlambdaModel FlambdaNominalSpec
  FlambdaValueSpec FlambdaSemanticsSpec FlambdaBindersSpec.
From OxCamlFlambda2Types Require FlambdaTypingEnv.
From SimplifyPort Require Import Port_monad Kit_laws.
From SimplifyPortAgainstModel Require FlambdaModelExitsSpec
  SimplifyExprStateLawsSpec SimplifyJoinUseEnvSpec
  SimplifyLetContToHandlerTraceSpec SimplifyLetContToKeptHandlerTraceSpec
  SimplifyLetContDownSpec SimplifyLetContRebuildCallsSpec
  SimplifyLetContUpClausesSpec SimplifyLetContUpSpec.
From SimplifyPort.decl Require Flambda Flambda_primitive.
From SimplifyPortAgainstModel Require SimplifyLetStaticCaseSpec
  SimplifyExprInlineUseReadingsSpec SimplifyExprExtraUseReadingsSpec.
From SimplifyPortAgainstModel Require Export SimplifyExprCorrectSpec.

(* THE WAY DOWN, at the choice. *)
Definition simplify_let_cont_down_correct_statement : Prop :=
  forall (starts : run_start -> Prop) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings)
    (Ss : ocaml_state -> switch_readings)
    (Gs : ocaml_state -> SimplifyLetStaticCaseSpec.static_readings)
    (Us : ocaml_state -> up_readings) (Ws : ocaml_state -> rewrite_readings)
    (Is : ocaml_state -> inline_readings)
    (Iu :
       ocaml_state -> SimplifyExprInlineUseReadingsSpec.inline_use_readings)
    (Ps : ocaml_state -> SimplifyExprExtraUseReadingsSpec.extra_use_readings)
    (PRp :
       ocaml_state -> SimplifyPort.decl.Flambda_primitive.t ->
       FlambdaModel.named -> Prop)
    (PRt :
       ocaml_state -> SimplifyPort.decl.Flambda.Named.t ->
       FlambdaModel.named -> Prop)
    (good : good_type),
    SimplifyExprStateLawsSpec.reading_follows (record_states starts)
      (fun s => cont_of (Xs s)) ->
    (forall (tenv : FlambdaTypingEnv.Typing_env.t)
       (statics : FlambdaValueSpec.static_env)
       (valuation : FlambdaSemanticsSpec.env),
       SimplifyJoinUseEnvSpec.use_good tenv statics valuation ->
       good tenv statics valuation) ->
    SimplifyLetContDownSpec.let_cont_text (record_states starts) ->
    SimplifyLetContToHandlerTraceSpec.enter_flow_keeps
      (record_states starts) ->
    SimplifyLetContToHandlerTraceSpec.lifting_fold_keeps
      (record_states starts) ->
    SimplifyLetContToKeptHandlerTraceSpec.lifting_types_keep
      (record_states starts) ->
    correct_down_case starts Rs Xs Ss Gs Us Ws Is Iu Ps PRp PRt good
      is_let_cont.

(* THE WAY UP, at the choice. *)
Definition simplify_let_cont_up_correct_statement : Prop :=
  forall (starts : run_start -> Prop) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings)
    (Ss : ocaml_state -> switch_readings)
    (Gs : ocaml_state -> SimplifyLetStaticCaseSpec.static_readings)
    (Us : ocaml_state -> up_readings) (Ws : ocaml_state -> rewrite_readings)
    (Is : ocaml_state -> inline_readings)
    (Iu :
       ocaml_state -> SimplifyExprInlineUseReadingsSpec.inline_use_readings)
    (Ps : ocaml_state -> SimplifyExprExtraUseReadingsSpec.extra_use_readings)
    (PRp :
       ocaml_state -> SimplifyPort.decl.Flambda_primitive.t ->
       FlambdaModel.named -> Prop)
    (PRt :
       ocaml_state -> SimplifyPort.decl.Flambda.Named.t ->
       FlambdaModel.named -> Prop)
    (good : good_type),
    (forall s : ocaml_state, simplified_eliminator (Xs s)) ->
    SimplifyLetContRebuildCallsSpec.let_cont_eliminators ->
    SimplifyLetContRebuildCallsSpec.rebuild_let_cont_text ->
    correct_up_case starts Rs Xs Ss Gs Us Ws Is Iu Ps PRp PRt good
      is_let_cont.

(* [the_answers_ok] GOES INSIDE: [the_answers_ok] of a [Let_cont] that
   is not recursive, under some answers, gives [the_answers_ok] of
   the handler's term and [the_answers_ok] of the body, each under
   [answers_inside] of the continuation, the handler and those
   answers (SimplifyLetContUpClausesSpec.v), UNDER THREE CONDITIONS
   ON THE TERM: no variable of a list that the handler's term or the
   body binds is free in the handler; the code of the handler's term
   is closed ([code_closed]); no continuation that the handler's
   term or the body binds is free in the handler's term. *)
Definition let_cont_answers_ok_inside_statement : Prop :=
  forall (k : FlambdaModel.continuation)
    (params : list FlambdaModel.variable)
    (metadata : FlambdaModel.handler_metadata)
    (handler body : FlambdaModel.expr)
    (after : FlambdaModelExitsSpec.answers),
    the_answers_ok
      (FlambdaModel.Let_cont_non_recursive k
         (FlambdaModel.Handler params metadata handler) body)
      after ->
    (forall (l : list FlambdaModel.variable) (x : FlambdaModel.variable),
       binds_list handler l \/ binds_list body l ->
       In x l ->
       ~ FlambdaNominalSpec.var_free_in_handler x
           (FlambdaModel.Handler params metadata handler)) ->
    FlambdaBindersSpec.code_closed handler = true ->
    (forall k1 : FlambdaModel.continuation,
       binds_cont handler k1 \/ binds_cont body k1 ->
       ~ FlambdaNominalSpec.cont_free_in_expr k1 handler) ->
    the_answers_ok handler
      (SimplifyLetContUpClausesSpec.answers_inside k
         (FlambdaModel.Handler params metadata handler) after)
    /\ the_answers_ok body
         (SimplifyLetContUpClausesSpec.answers_inside k
            (FlambdaModel.Handler params metadata handler) after).
