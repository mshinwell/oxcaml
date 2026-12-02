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

(* THE WAY UP OF A [Let_cont] THAT IS NOT RECURSIVE AND IS KEPT, WITH
   OR WITHOUT EXTRA PARAMETERS: ONE CLAUSE OF [asks_up] FOR THE TWO.
   A definition and two statements; the proofs are in
   SimplifyLetContKeptOrExtraUpClausesProofs.v.

   WHY. There are two clauses of the way up of a kept [Let_cont]:
   [let_cont_kept_asks_up_clause]
   (SimplifyLetContKeptUpClausesSpec.v) and, with extra parameters,
   [let_cont_kept_extra_asks_up_clause]
   (SimplifyLetContKeptExtraUpClausesSpec.v). No file of these
   proofs has a statement that one gives the other. By their texts:
   the first SUPPOSES that every exit of the body by the
   continuation admits the environment of the handler
   ([exits_admit], a hypothesis of its nest) and is silent at an
   environment of which that is not known; the second supposes
   nothing of the exits, and AMONG WHAT IT ASKS at the rebuilding of
   the body ([up_kept_extra_body_asks]; the whole is the
   definition), of some extra parameters, what may be passed for
   them and an environment, is [exits_admit_masked] of the body;
   and each is of every environment at which the handler's term
   has its data. Nor is it shown that the two hold together where
   a [Let_cont] is made with an extra parameter. AMONG WHAT EACH
   ASKS AT THE END ([up_kept_end_asks], [up_kept_extra_end_asks];
   the whole is the two definitions), for every term that the
   rebuilt handler read as, a rebuilding of the handler's term
   under the environment of the handler and the answers of the
   [Let_cont], whose free variables are the names that the
   accumulator handed by the handler's rebuilding had, and every
   term that the rebuilt body read as, whose free variables are the
   names that the accumulator handed by the body's rebuilding had:
   the first asks that the expression made reads as a [Let_cont]
   whose handler has the parameters that its mask keeps; the
   second, as one whose handler has, at the places, those and the
   extra parameters that its second mask keeps.

   THE CLAUSE ([let_cont_kept_or_extra_asks_up_clause]): EITHER the
   data of the kept form with the clause of the kept form, OR the
   clause with extra parameters.

   WHY THE LEFT SIDE CARRIES THE DATA OF THE KEPT FORM. The case of
   the induction is given the data of the term and the clause. The
   data may be those with extra parameters
   ([let_cont_kept_extra_data_of]), which say nothing of the exits,
   and the run of the kept form takes [exits_admit] from the data
   of the kept form. So where the clause of the kept form is the
   side that holds, the data of the kept form are had with it. They
   are at the data of the two terms inside ([term_data]), as the
   induction gives them.

   THE TWO STATEMENTS.
   1. [let_cont_two_clauses_give_statement]: WHAT A CHOICE WITH THE
      TWO FORMS ASKS ON THE WAY UP OF SUCH A [Let_cont] GIVES WHAT A
      CHOICE WITH THIS CLAUSE ASKS THERE. Where the data of a
      [Let_cont] give the inlined form or the kept form, the
      simplified expression has the data of the term, and the
      clause of the inlined form ([let_cont_asks_up_clause],
      SimplifyLetContUpClausesSpec.v) and the clause of the kept
      form hold: the clause of the inlined form and this clause
      hold. Of data of the kept form: the left side. Of data of the
      inlined form: the right side, whose nest is of parts without
      the mark "a single inlinable use" while the parts have it;
      that code is closed in the body is had from the clause of the
      kept form. That parts with the mark are not parts without it
      is had from the claim of the eliminators
      ([let_cont_eliminators], SimplifyLetContRebuildCallsSpec.v),
      a premise.
      IT IS AT ONE ARGUMENT [Wks] (the data of the terms inside).
      The clauses name the data of the terms inside both in what
      they suppose and in what they ask; nothing here says that a
      clause at one [Wks] gives the clause at another with more
      forms.
   2. [let_cont_kept_or_extra_asks_up_monotone_statement]: the
      clause gives more of a larger predicate for the terms inside.
   The clause with extra parameters gives this clause by its
   definition (the right side).

   WHAT STAYS ASKED: all that the clause of the side that holds
   asks; the heads of the two files named first say it.

   This file follows no file of the compiler: it names two clauses
   of these proofs and writes out no call of the Rocq text of
   Simplify. *)

From Stdlib Require Import ZArith List.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaValueSpec FlambdaSemanticsSpec FlambdaBindersSpec.
From OxCamlFlambda2Types Require Import FlambdaTypingEnv.
From SimplifyPort Require Import Port_monad Kit_laws.
From SimplifyPort.decl Require Simplified_expr Upwards_acc.
From SimplifyPortAgainstModel Require Import FlambdaModelExitsSpec.
From SimplifyPortAgainstModel Require Import SimplifyExprInductionSpec
  SimplifyLetContRebuildCallsSpec SimplifyLetContUpClausesSpec
  SimplifyLetContKeptUpClausesSpec SimplifyLetContKeptExtraUpClausesSpec.
(* The names of the states, last. *)
From SimplifyPortAgainstModel Require Import SimplifyStatesSpec
  SimplifyCodesDecl SimplifyReachedSpec SimplifyTextCallsSpec.
Import ListNotations.

Local Abbreviation SEt := SimplifyPort.decl.Simplified_expr.t.
Local Abbreviation UAt := SimplifyPort.decl.Upwards_acc.t.
Local Abbreviation asks_up_type :=
  (ocaml_state -> UAt -> Typing_env.t -> SEt -> FlambdaModel.expr -> Prop).

(* ======================================================================== *)
(* 1. The clause                                                            *)
(* ======================================================================== *)

(* THE CLAUSE OF [asks_up] AT A [Let_cont] THAT IS NOT RECURSIVE AND IS
   KEPT, WITH OR WITHOUT EXTRA PARAMETERS; [A] is what the terms
   inside ask. EITHER the simplified expression has the data of the
   kept form ([let_cont_kept_data_of], at the data of the two terms
   inside) AND the clause of the kept form holds, OR the clause with
   extra parameters holds. *)
Definition let_cont_kept_or_extra_asks_up_clause (St : states)
    (Rs : ocaml_state -> readings) (Xs : ocaml_state -> expr_readings)
    (Ss : ocaml_state -> switch_readings) (Wks : ocaml_state -> in_work)
    (Us : ocaml_state -> up_readings) (good : good_type)
    (covered : FlambdaModel.expr -> Prop) (answers_of : answers_of_type)
    (answers_ok : FlambdaModel.expr -> answers -> Prop)
    (acc_ok : ocaml_state -> UAt -> Prop) (A : asks_up_type)
    (s : ocaml_state) (uacc : UAt) (tenv : Typing_env.t) (se : SEt)
    (k_m : continuation) (h_m : continuation_handler)
    (body_m : FlambdaModel.expr) : Prop :=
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

(* WHAT A CHOICE WITH THE TWO FORMS ASKS ON THE WAY UP OF A [Let_cont]
   THAT IS NOT RECURSIVE GIVES WHAT A CHOICE WITH THIS CLAUSE ASKS
   THERE, at one argument [Wks]. Where the data of a [Let_cont] of
   [Wks] give the inlined form or the kept form, the simplified
   expression has the data of the term, and the clause of the
   inlined form and the clause of the kept form hold: the clause of
   the inlined form and the clause of this file hold. With the claim
   of the eliminators ([let_cont_eliminators],
   SimplifyLetContRebuildCallsSpec.v), by which parts with the mark
   "a single inlinable use" are not parts without it. *)
Definition let_cont_two_clauses_give_statement : Prop :=
  forall (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings)
    (Ss : ocaml_state -> switch_readings) (Wks : ocaml_state -> in_work)
    (Us : ocaml_state -> up_readings) (good : good_type)
    (covered : FlambdaModel.expr -> Prop) (answers_of : answers_of_type)
    (answers_ok : FlambdaModel.expr -> answers -> Prop)
    (acc_ok : ocaml_state -> UAt -> Prop) (A : asks_up_type)
    (s : ocaml_state) (uacc : UAt) (tenv : Typing_env.t) (se : SEt)
    (k_m : continuation) (h_m : continuation_handler)
    (body_m : FlambdaModel.expr),
    let_cont_eliminators ->
    (* The data of a [Let_cont] give one of the two forms. *)
    (forall (D_h D_b : inner_data) (tenv0 : Typing_env.t) (k : continuation)
       (h : continuation_handler) (body : FlambdaModel.expr) (se0 : SEt),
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

(* THE CLAUSE GIVES MORE OF A LARGER [A]: its two clauses do, and the
   data of the kept form do not name [A]. *)
Definition let_cont_kept_or_extra_asks_up_monotone_statement : Prop :=
  forall (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings)
    (Ss : ocaml_state -> switch_readings) (Wks : ocaml_state -> in_work)
    (Us : ocaml_state -> up_readings) (good : good_type)
    (covered : FlambdaModel.expr -> Prop) (answers_of : answers_of_type)
    (answers_ok : FlambdaModel.expr -> answers -> Prop)
    (acc_ok : ocaml_state -> UAt -> Prop) (A A' : asks_up_type),
    (forall (s : ocaml_state) (uacc : UAt) (tenv : Typing_env.t) (se : SEt)
       (e_m : FlambdaModel.expr),
       A s uacc tenv se e_m -> A' s uacc tenv se e_m) ->
    forall (s : ocaml_state) (uacc : UAt) (tenv : Typing_env.t) (se : SEt)
      (k_m : continuation) (h_m : continuation_handler)
      (body_m : FlambdaModel.expr),
      let_cont_kept_or_extra_asks_up_clause St Rs Xs Ss Wks Us good covered
        answers_of answers_ok acc_ok A s uacc tenv se k_m h_m body_m ->
      let_cont_kept_or_extra_asks_up_clause St Rs Xs Ss Wks Us good covered
        answers_of answers_ok acc_ok A' s uacc tenv se k_m h_m body_m.
