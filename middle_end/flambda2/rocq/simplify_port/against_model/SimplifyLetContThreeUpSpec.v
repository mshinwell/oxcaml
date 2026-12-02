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

(* THE WAY UP OF A [Let_cont] THAT IS NOT RECURSIVE, WITH THE THREE
   FORMS OF ITS DATA: THE CASE OF THE INDUCTION OVER A TERM
   (SimplifyExprInductionSpec.v) for a choice whose data of such a
   [Let_cont] are the inlined form, the kept form OR the form with
   extra parameters. The statement only; the proof is in
   SimplifyLetContThreeUpProofs.v.

   WHAT IS STATED ([let_cont_three_up_statement]): the premise
   [up_case] of the induction at [is_let_cont], for every data of a
   [Let_cont] that give [let_cont_data_of]
   (SimplifyLetContUpClausesSpec.v), [let_cont_kept_data_of]
   (SimplifyLetContKeptUpClausesSpec.v) or
   [let_cont_kept_extra_data_of]
   (SimplifyLetContKeptExtraUpClausesSpec.v), and every [asks_up]
   that gives, at such a term, [let_cont_asks_up_clause] and
   [let_cont_kept_or_extra_asks_up_clause]
   (SimplifyLetContKeptOrExtraUpClausesSpec.v).

   HOW. By the three runs, unchanged: [let_cont_up_run]
   (SimplifyLetContBothUpSpec.v) of data of the inlined form;
   [let_cont_kept_up_run] (SimplifyLetContKeptUpSpec.v) where the
   left side of the clause holds, with the data of the kept form
   that it carries; [let_cont_kept_extra_up_run]
   (SimplifyLetContKeptExtraUpSpec.v) where the right side holds,
   with the data given (the data of the kept form give those with
   extra parameters).

   THE PREMISES: those of [let_cont_both_up_statement]
   (SimplifyLetContBothUpSpec.v), beside the two on the data and on
   [asks_up] that are said above. FOUR CLAIMS, ASSUMED:
   - the one field of the landed group [simplified_eliminator]
     ([match_t_parts], SimplifyExprFormsSpec.v), at the readings of
     every state: the eliminator of a simplified expression runs
     its function on the four parts that the reading gives;
   - [let_cont_eliminators] (SimplifyLetContRebuildCallsSpec.v),
     which is two: the eliminator of the handlers of a [Let_cont],
     on what the maker made of four parts, runs its function on
     those parts; the eliminator of one handler, on what its maker
     made of seven parts, runs its function on those parts;
   - [rebuild_let_cont_text] (the same file): the declared
     [rebuild_let_cont] returns as its text, where the function that
     rebuilds an expression is [rebuild_expr] at a fuel: one way, of
     a return, at the same fuel, with the same answer and the same
     state after.
   AND A CONDITION ON THE PREDICATE [answers_ok] THAT IS GIVEN
   ([answers_ok_gives_kept], SimplifyLetContKeptUpSpec.v): of a
   [Let_cont] that is not recursive it gives that the answers avoid
   its continuation and are stable in the parameters of its
   handler. That the answers avoid the continuation, which the run
   with extra parameters takes, is its first half.

   NOTHING HERE IS OF THE WAY DOWN, and nothing here shows a clause
   of a run.

   This file follows no file of the compiler. *)

From Stdlib Require Import ZArith List.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaValueSpec FlambdaSemanticsSpec FlambdaBindersSpec.
From OxCamlFlambda2Types Require Import FlambdaTypingEnv.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.Simplify_expr.
From SimplifyPort.decl Require Continuation Downwards_acc Flambda
  Rebuilt_expr Simplified_expr Simplify_common Upwards_acc.
From SimplifyPortAgainstModel Require Import FlambdaModelExitsSpec.
From SimplifyPortAgainstModel Require Import SimplifyExprInductionSpec
  SimplifyLetContRebuildCallsSpec SimplifyLetContKeptRebuildCallsSpec
  SimplifyLetContUpClausesSpec SimplifyLetContKeptUpClausesSpec
  SimplifyLetContKeptUpSpec SimplifyLetContKeptExtraUpClausesSpec
  SimplifyLetContKeptOrExtraUpClausesSpec.
(* The names of the states, last. *)
From SimplifyPortAgainstModel Require Import SimplifyStatesSpec
  SimplifyCodesDecl SimplifyReachedSpec SimplifyTextCallsSpec.
Import ListNotations.

Local Abbreviation DAt := SimplifyPort.decl.Downwards_acc.t.
Local Abbreviation SEt := SimplifyPort.decl.Simplified_expr.t.
Local Abbreviation UAt := SimplifyPort.decl.Upwards_acc.t.
Local Abbreviation Kc := SimplifyPort.decl.Continuation.t.
Local Abbreviation FlE := SimplifyPort.decl.Flambda.Expr.t.

(* THE PREMISE [up_case] OF THE INDUCTION AT [is_let_cont], WITH THE
   THREE FORMS OF THE DATA: for every data of a [Let_cont] that give
   [let_cont_data_of], [let_cont_kept_data_of] or
   [let_cont_kept_extra_data_of], and every [asks_up] that gives, at
   such a term, the clause of the inlined form and
   [let_cont_kept_or_extra_asks_up_clause]. THE FOUR OTHER PREMISES
   are [simplified_eliminator] at the readings of every state,
   [let_cont_eliminators], [rebuild_let_cont_text], and
   [answers_ok_gives_kept] of the [answers_ok] that is given: four
   of the six premises of [let_cont_both_up_statement]
   (SimplifyLetContBothUpSpec.v), whose two others are on the data
   and on [asks_up], with two forms. *)
Definition let_cont_three_up_statement : Prop :=
  forall (starts : run_start -> Prop) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings)
    (Ss : ocaml_state -> switch_readings) (Wks : ocaml_state -> in_work)
    (Us : ocaml_state -> up_readings)
    (Ws : ocaml_state -> rewrite_readings)
    (Is : ocaml_state -> inline_readings) (good : good_type)
    (covered : FlambdaModel.expr -> Prop)
    (uses_of : ocaml_state -> DAt -> Kc -> uses_type -> Prop)
    (kept : ocaml_state -> DAt -> ocaml_state -> DAt -> Prop)
    (reads : ocaml_state -> FlE -> FlambdaModel.expr -> Prop)
    (asks :
       ocaml_state -> DAt -> Typing_env.t -> (Kc -> handler_metadata) ->
       FlE -> FlambdaModel.expr -> Prop)
    (answers_of : answers_of_type)
    (answers_ok : FlambdaModel.expr -> answers -> Prop)
    (asks_up :
       ocaml_state -> UAt -> Typing_env.t -> SEt -> FlambdaModel.expr ->
       Prop)
    (acc_ok : ocaml_state -> UAt -> Prop),
    let St := record_states starts in
    (forall s : ocaml_state, simplified_eliminator (Xs s)) ->
    let_cont_eliminators ->
    rebuild_let_cont_text ->
    answers_ok_gives_kept answers_ok ->
    (* The data of a [Let_cont] give one of the three forms. *)
    (forall (s : ocaml_state) (D_h D_b : inner_data) (tenv : Typing_env.t)
       (k : continuation) (h : continuation_handler)
       (body : FlambdaModel.expr) (se : SEt),
       let_cont_data (Wks s) D_h D_b tenv k h body se ->
       let_cont_data_of (Xs s) D_h D_b tenv k h body se
       \/ let_cont_kept_data_of (Xs s) good D_h D_b tenv k h body se
       \/ let_cont_kept_extra_data_of (Xs s) D_h D_b tenv k se) ->
    (* [asks_up] gives the clause of the inlined form and the clause
       of a kept [Let_cont], with or without extra parameters. *)
    (forall (s : ocaml_state) (uacc : UAt) (tenv : Typing_env.t) (se : SEt)
       (k_m : continuation) (h_m : continuation_handler)
       (body_m : FlambdaModel.expr),
       asks_up s uacc tenv se (Let_cont_non_recursive k_m h_m body_m) ->
       let_cont_asks_up_clause St Rs Xs Ss Wks Us good covered answers_of
         answers_ok acc_ok asks_up s uacc tenv se k_m h_m body_m
       /\ let_cont_kept_or_extra_asks_up_clause St Rs Xs Ss Wks Us good
            covered answers_of answers_ok acc_ok asks_up s uacc tenv se k_m
            h_m body_m) ->
    up_case St Rs Xs Ss Wks Us Ws Is good covered uses_of kept reads asks
      answers_of answers_ok asks_up acc_ok is_let_cont.
