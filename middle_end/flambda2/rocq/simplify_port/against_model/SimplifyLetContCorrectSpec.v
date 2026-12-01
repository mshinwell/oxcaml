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
   WHICH HAS THE TWO FORMS OF SUCH A [Let_cont]: the handler put at
   its one use, and the handler kept. The premises
   [correct_down_case] and [correct_up_case] at [is_let_cont], from
   the two theorems of the case with the two forms
   ([let_cont_both_down], SimplifyLetContBothDownProofs.v;
   [let_cont_both_up], SimplifyLetContBothUpProofs.v). The statements
   only; the proofs are in SimplifyLetContCorrectProofs.v.

   WHAT THE CHOICE GIVES: at a [Let_cont] that is not recursive its
   arm of [reads] is [let_cont_reads_clause]; its arm of [asks] is
   the clause of the inlined form OR the clause of the kept form
   ([let_cont_asks_clause], [let_cont_kept_asks_clause]); its arm of
   [asks_up] is the two clauses of the way up together
   ([let_cont_asks_up_clause], [let_cont_kept_asks_up_clause]); and
   its data of such a [Let_cont] are [let_cont_data_of] or
   [let_cont_kept_data_of]. So the premises of the two theorems on
   [reads], [asks], [asks_up] and the data hold at the choice; and
   the premise [answers_ok_gives_kept] of the way up holds of
   [the_answers_ok] ([the_answers_ok_gives_kept],
   SimplifyLetContKeptAnswersProofs.v).

   WHAT THE TWO STATEMENTS STILL TAKE, the other premises of the two
   theorems:
   - of the way down: the reading of a continuation follows the
     states ([reading_follows]); [use_good] gives [good]; A CLAIM,
     ASSUMED, of the text ([let_cont_text]); THREE KEEPINGS, ASSUMED
     ([enter_flow_keeps], [lifting_fold_keeps]; and
     [lifting_types_keep], which the kept form takes);
   - of the way up: the landed group [simplified_eliminator] at the
     readings of every state; THREE CLAIMS, ASSUMED
     ([let_cont_eliminators], which is two, and
     [rebuild_let_cont_text]).

   WHAT THE CLAUSES ASK AND NOTHING SHOWS is in the heads of
   SimplifyLetContClausesSpec.v and SimplifyLetContUpClausesSpec.v
   (the inlined form) and of SimplifyLetContKeptClausesSpec.v and
   SimplifyLetContKeptUpClausesSpec.v (the kept form): on the way
   down, the environment of the handler (made of the one use; or
   one that every exit of the body by the continuation admits); on
   the way up, the conditions that select the branch, the readings
   of the accumulators along the path, the data of the two terms
   inside at the later states, [answers_ok] of them, and what holds
   at the end. NOT COVERED BY EITHER FORM: among others, a kept
   handler that is an exception handler, and a rewrite that keeps an
   extra parameter.

   A THIRD STATEMENT, FOR ONE OF THOSE CONDITIONS
   ([let_cont_answers_ok_inside_statement]): [the_answers_ok] of the
   [Let_cont] under some answers gives [the_answers_ok] of the
   handler's term and of the body under the answers through the
   handler, UNDER THREE CONDITIONS ON THE TERM: no variable of a list
   that the handler's term or the body binds is free in the handler;
   the code of the handler's term is closed; no continuation that the
   handler's term or the body binds is free in the handler's term.
   They are facts of the term alone; nothing here shows them of a
   term. The last two are for the third part of [the_answers_ok]
   (the answers avoid every continuation that the term binds). From
   the landed [answers_through_fail_any_statement],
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
From SimplifyPortAgainstModel Require SimplifyLetStaticCaseSpec
  SimplifyExprInlineUseReadingsSpec.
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
    correct_down_case starts Rs Xs Ss Gs Us Ws Is Iu good is_let_cont.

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
    (good : good_type),
    (forall s : ocaml_state, simplified_eliminator (Xs s)) ->
    SimplifyLetContRebuildCallsSpec.let_cont_eliminators ->
    SimplifyLetContRebuildCallsSpec.rebuild_let_cont_text ->
    correct_up_case starts Rs Xs Ss Gs Us Ws Is Iu good is_let_cont.

(* [the_answers_ok] GOES INSIDE, where no variable of a list that the
   handler's term or the body binds is free in the handler. *)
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
