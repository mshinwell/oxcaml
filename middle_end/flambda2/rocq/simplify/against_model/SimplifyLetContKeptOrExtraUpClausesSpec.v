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

(* This file defines the clause of [asks_up], the premise of the way up of
   the induction over a term, at a [Let_cont] that is not recursive and whose
   handler is kept, with or without extra parameters. It states two theorems
   about it, proved in SimplifyLetContKeptOrExtraUpClausesProofs.v. README.md
   explains the terms the way up and the induction over a term.

   The kept clause ([let_cont_kept_asks_up_clause] of
   SimplifyLetContKeptUpClausesSpec.v) takes as a premise [exits_admit] of the
   body, the continuation and an environment of the handler. The clause with
   extra parameters ([let_cont_kept_extra_asks_up_clause] of
   SimplifyLetContKeptExtraUpClausesSpec.v) takes no premise on these exits; at
   the rebuilding of the body it asks [exits_admit_masked] of the body, at some
   extra parameters, a relation specifying which values may be passed for them
   and an environment. No statement of the folder gives one clause from the
   other, so the clause here is the disjunction of the two. Its kept side also
   asks the data of the kept form ([let_cont_kept_data_of]; the data of a term
   are what [term_data] of SimplifyExprFormsSpec.v says of it under an
   environment). The case of the induction may be given the data with extra
   parameters, which say nothing of the exits, while the case of the kept form
   (SimplifyLetContKeptUpSpec.v) takes [exits_admit] from its own data.

   The first theorem says that, under premises, the inlined clause
   ([let_cont_asks_up_clause]) with the kept clause gives the inlined clause
   with this clause; the second, that the clause is monotone. The file
   follows no file of the compiler. *)

From Stdlib Require Import ZArith List.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaValueSpec FlambdaSemanticsSpec FlambdaBindersSpec.
From OxCamlFlambda2Types Require Import FlambdaTypingEnv.
From Simplify Require Import Port_monad Kit_laws.
From Simplify.decl Require Simplified_expr Upwards_acc.
From SimplifyAgainstModel Require Import FlambdaModelExitsSpec.
From SimplifyAgainstModel Require Import SimplifyExprInductionSpec
  SimplifyLetContRebuildCallsSpec SimplifyLetContUpClausesSpec
  SimplifyLetContKeptUpClausesSpec SimplifyLetContKeptExtraUpClausesSpec.
(* The files that name the states come last. *)
From SimplifyAgainstModel Require Import SimplifyStatesSpec
  SimplifyCodesDecl SimplifyReachedSpec SimplifyTextCallsSpec.
Import ListNotations.

Local Abbreviation SEt := Simplify.decl.Simplified_expr.t.
Local Abbreviation UAt := Simplify.decl.Upwards_acc.t.
Local Abbreviation asks_up_type :=
  (ocaml_state -> UAt -> Typing_env.t -> SEt -> FlambdaTermLanguage.expr -> Prop).

(* ======================================================================== *)
(* 1. The clause                                                            *)
(* ======================================================================== *)

(* [A] is what the terms inside ask. Either the simplified expression has
   the data of the kept form, at the data of the handler's term and of the
   body, and the kept clause holds, or the clause with extra parameters does. *)
Definition let_cont_kept_or_extra_asks_up_clause (St : states)
    (Rs : ocaml_state -> readings) (Xs : ocaml_state -> expr_readings)
    (Ss : ocaml_state -> switch_readings) (Wks : ocaml_state -> in_work)
    (Us : ocaml_state -> up_readings) (good : good_type)
    (covered : FlambdaTermLanguage.expr -> Prop) (answers_of : answers_of_type)
    (answers_ok : FlambdaTermLanguage.expr -> answers -> Prop)
    (acc_ok : ocaml_state -> UAt -> Prop) (A : asks_up_type)
    (s : ocaml_state) (uacc : UAt) (tenv : Typing_env.t) (se : SEt)
    (k_m : continuation) (h_m : continuation_handler)
    (body_m : FlambdaTermLanguage.expr) : Prop :=
  (let_cont_kept_data_of (Xs s) good
     (term_data (Rs s) (Xs s) (Ss s) (Wks s) good (handler_term h_m))
     (term_data (Rs s) (Xs s) (Ss s) (Wks s) good body_m) tenv k_m h_m
     body_m se
   /\ let_cont_kept_asks_up_clause St Rs Xs Ss Wks Us good covered
        answers_of answers_ok acc_ok A s uacc tenv se k_m h_m body_m)
  \/ let_cont_kept_extra_asks_up_clause St Rs Xs Ss Wks Us good covered
       answers_of answers_ok acc_ok A s uacc tenv se k_m h_m body_m.

(* ======================================================================== *)
(* 2. What the two clauses asked together give                              *)
(* ======================================================================== *)

(* The same [Wks] stands in the premises and in the conclusion. The inlined
   clause is [let_cont_asks_up_clause] (SimplifyLetContUpClausesSpec.v), and
   the inlined form [let_cont_data_of]. *)
Definition let_cont_two_clauses_give_statement : Prop :=
  forall (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings)
    (Ss : ocaml_state -> switch_readings) (Wks : ocaml_state -> in_work)
    (Us : ocaml_state -> up_readings) (good : good_type)
    (covered : FlambdaTermLanguage.expr -> Prop) (answers_of : answers_of_type)
    (answers_ok : FlambdaTermLanguage.expr -> answers -> Prop)
    (acc_ok : ocaml_state -> UAt -> Prop) (A : asks_up_type)
    (s : ocaml_state) (uacc : UAt) (tenv : Typing_env.t) (se : SEt)
    (k_m : continuation) (h_m : continuation_handler)
    (body_m : FlambdaTermLanguage.expr),
    let_cont_eliminators ->
    (* The data of every [Let_cont] at [Wks s] give one of the two forms. *)
    (forall (D_h D_b : inner_data) (tenv0 : Typing_env.t) (k : continuation)
       (h : continuation_handler) (body : FlambdaTermLanguage.expr) (se0 : SEt),
       let_cont_data (Wks s) D_h D_b tenv0 k h body se0 ->
       let_cont_data_of (Xs s) D_h D_b tenv0 k h body se0
       \/ let_cont_kept_data_of (Xs s) good D_h D_b tenv0 k h body se0) ->
    term_data (Rs s) (Xs s) (Ss s) (Wks s) good
      (Let_cont_non_recursive k_m h_m body_m) tenv se ->
    let_cont_asks_up_clause St Rs Xs Ss Wks Us good covered answers_of
      answers_ok acc_ok A s uacc tenv se k_m h_m body_m
    /\ let_cont_kept_asks_up_clause St Rs Xs Ss Wks Us good covered
         answers_of answers_ok acc_ok A s uacc tenv se k_m h_m body_m ->
    let_cont_asks_up_clause St Rs Xs Ss Wks Us good covered answers_of
      answers_ok acc_ok A s uacc tenv se k_m h_m body_m
    /\ let_cont_kept_or_extra_asks_up_clause St Rs Xs Ss Wks Us good covered
         answers_of answers_ok acc_ok A s uacc tenv se k_m h_m body_m.

(* ======================================================================== *)
(* 3. The clause is monotone                                                *)
(* ======================================================================== *)

(* If [A] implies [A'], the clause at [A] implies the clause at [A']: both
   clauses do so, and the data of the kept form do not depend on [A]. *)
Definition let_cont_kept_or_extra_asks_up_monotone_statement : Prop :=
  forall (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings)
    (Ss : ocaml_state -> switch_readings) (Wks : ocaml_state -> in_work)
    (Us : ocaml_state -> up_readings) (good : good_type)
    (covered : FlambdaTermLanguage.expr -> Prop) (answers_of : answers_of_type)
    (answers_ok : FlambdaTermLanguage.expr -> answers -> Prop)
    (acc_ok : ocaml_state -> UAt -> Prop) (A A' : asks_up_type),
    (forall (s : ocaml_state) (uacc : UAt) (tenv : Typing_env.t) (se : SEt)
       (e_m : FlambdaTermLanguage.expr),
       A s uacc tenv se e_m -> A' s uacc tenv se e_m) ->
    forall (s : ocaml_state) (uacc : UAt) (tenv : Typing_env.t) (se : SEt)
      (k_m : continuation) (h_m : continuation_handler)
      (body_m : FlambdaTermLanguage.expr),
      let_cont_kept_or_extra_asks_up_clause St Rs Xs Ss Wks Us good covered
        answers_of answers_ok acc_ok A s uacc tenv se k_m h_m body_m ->
      let_cont_kept_or_extra_asks_up_clause St Rs Xs Ss Wks Us good covered
        answers_of answers_ok acc_ok A' s uacc tenv se k_m h_m body_m.
