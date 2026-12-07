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

(* The statement here, proved in SimplifyLetContThreeUpProofs.v, is the case
   of the induction over a term (SimplifyExprInductionSpec.v) for the way up
   at a [Let_cont] that is not recursive. README.md explains the terms
   induction over a term, the way up, reading and contract.

   [let_cont_three_up_statement] states that [up_case] holds at [is_let_cont]
   when the data of such a [Let_cont] have one of three forms: inlined
   ([let_cont_data_of]), kept ([let_cont_kept_data_of]) or kept with extra
   parameters ([let_cont_kept_extra_data_of]), and [asks_up] implies both
   [let_cont_asks_up_clause] and [let_cont_kept_or_extra_asks_up_clause].
   Its other premises are those of [let_cont_both_up_statement]
   (SimplifyLetContBothUpSpec.v). Three of them hold four unproved claims:
   the field of [simplified_eliminator] (SimplifyExprFormsSpec.v) at the
   readings of every state, the two claims of [let_cont_eliminators], and
   [rebuild_let_cont_text] (SimplifyLetContRebuildCallsSpec.v). The fourth,
   [answers_ok_gives_kept] (SimplifyLetContKeptUpSpec.v), is a premise on
   [answers_ok].
   This file follows no file of the compiler. *)

From Stdlib Require Import ZArith List.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaValueSpec FlambdaSemanticsSpec FlambdaBindersSpec.
From OxCamlFlambda2Types Require Import FlambdaTypingEnv.
From Simplify Require Import Port_monad Kit_laws.
Require Simplify.Simplify_expr.
From Simplify.decl Require Continuation Downwards_acc Flambda
  Rebuilt_expr Simplified_expr Simplify_common Upwards_acc.
From SimplifyAgainstModel Require Import FlambdaModelExitsSpec.
From SimplifyAgainstModel Require Import SimplifyExprInductionSpec
  SimplifyLetContRebuildCallsSpec SimplifyLetContKeptRebuildCallsSpec
  SimplifyLetContUpClausesSpec SimplifyLetContKeptUpClausesSpec
  SimplifyLetContKeptUpSpec SimplifyLetContKeptExtraUpClausesSpec
  SimplifyLetContKeptOrExtraUpClausesSpec.
(* The modules of the states are imported last. *)
From SimplifyAgainstModel Require Import SimplifyStatesSpec
  SimplifyCodesDecl SimplifyReachedSpec SimplifyTextCallsSpec.
Import ListNotations.

Local Abbreviation DAt := Simplify.decl.Downwards_acc.t.
Local Abbreviation SEt := Simplify.decl.Simplified_expr.t.
Local Abbreviation UAt := Simplify.decl.Upwards_acc.t.
Local Abbreviation Kc := Simplify.decl.Continuation.t.
Local Abbreviation FlE := Simplify.decl.Flambda.Expr.t.

(* The premise [up_case] of the induction holds at [is_let_cont] for data of
   a [Let_cont] of the three forms. *)
Definition let_cont_three_up_statement : Prop :=
  forall (starts : run_start -> Prop) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings)
    (Ss : ocaml_state -> switch_readings) (Wks : ocaml_state -> in_work)
    (Us : ocaml_state -> up_readings)
    (Ws : ocaml_state -> rewrite_readings)
    (Is : ocaml_state -> inline_readings) (good : good_type)
    (covered : FlambdaTermLanguage.expr -> Prop)
    (uses_of : ocaml_state -> DAt -> Kc -> uses_type -> Prop)
    (kept : ocaml_state -> DAt -> ocaml_state -> DAt -> Prop)
    (reads : ocaml_state -> FlE -> FlambdaTermLanguage.expr -> Prop)
    (asks :
       ocaml_state -> DAt -> Typing_env.t -> (Kc -> handler_metadata) ->
       FlE -> FlambdaTermLanguage.expr -> Prop)
    (answers_of : answers_of_type)
    (answers_ok : FlambdaTermLanguage.expr -> answers -> Prop)
    (asks_up :
       ocaml_state -> UAt -> Typing_env.t -> SEt -> FlambdaTermLanguage.expr ->
       Prop)
    (acc_ok : ocaml_state -> UAt -> Prop),
    let St := record_states starts in
    (forall s : ocaml_state, simplified_eliminator (Xs s)) ->
    let_cont_eliminators ->
    rebuild_let_cont_text ->
    answers_ok_gives_kept answers_ok ->
    (* The data of a [Let_cont] have one of the three forms
       (SimplifyLetContUpClausesSpec.v, SimplifyLetContKeptUpClausesSpec.v,
       SimplifyLetContKeptExtraUpClausesSpec.v). *)
    (* CR-someday mshinwell: The three data forms leave out a [Let_cont] that
       is not recursive and whose handler stays an exception handler. *)
    (forall (s : ocaml_state) (D_h D_b : inner_data) (tenv : Typing_env.t)
       (k : continuation) (h : continuation_handler)
       (body : FlambdaTermLanguage.expr) (se : SEt),
       let_cont_data (Wks s) D_h D_b tenv k h body se ->
       let_cont_data_of (Xs s) D_h D_b tenv k h body se
       \/ let_cont_kept_data_of (Xs s) good D_h D_b tenv k h body se
       \/ let_cont_kept_extra_data_of (Xs s) D_h D_b tenv k se) ->
    (* At such a term, [asks_up] gives the clause of the inlined form and
       [let_cont_kept_or_extra_asks_up_clause]
       (SimplifyLetContKeptOrExtraUpClausesSpec.v). *)
    (forall (s : ocaml_state) (uacc : UAt) (tenv : Typing_env.t) (se : SEt)
       (k_m : continuation) (h_m : continuation_handler)
       (body_m : FlambdaTermLanguage.expr),
       asks_up s uacc tenv se (Let_cont_non_recursive k_m h_m body_m) ->
       let_cont_asks_up_clause St Rs Xs Ss Wks Us good covered answers_of
         answers_ok acc_ok asks_up s uacc tenv se k_m h_m body_m
       /\ let_cont_kept_or_extra_asks_up_clause St Rs Xs Ss Wks Us good
            covered answers_of answers_ok acc_ok asks_up s uacc tenv se k_m
            h_m body_m) ->
    up_case St Rs Xs Ss Wks Us Ws Is good covered uses_of kept reads asks
      answers_of answers_ok asks_up acc_ok is_let_cont.
