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

(* The statement here, proved in SimplifyLetContRecursiveUpProofs.v, is the
   case of the way up at a recursive [Let_cont] in the induction over a term
   (SimplifyExprInductionSpec.v): [up_case] at [is_let_cont_recursive], at
   the states of record. README.md explains the terms way up, induction over
   a term, states of record, covered and [ok].

   [let_cont_rec_up_statement] concludes that if [up_below] holds at a fuel
   [f] (the way up at every smaller fuel), then [rebuild_expr] at [f]
   satisfies [up_at] at the covered terms that are recursive [Let_cont]s.
   By [up_at], when the initial state has [ok], [up_pre] holds and
   [rebuild_expr] returns, some run of [after_rebuild] at the same fuel
   gives the same result and final state. It starts in a later state with
   [ok], with a rebuilt expression and accumulator satisfying [up_post].

   The statement assumes that the data of a recursive [Let_cont] give
   [let_cont_rec_data_of]: the simplified expression is a [Let_cont] of one
   recursive group, and its rest has the data of the body. It assumes that
   [asks_up] gives at such a term the clause [let_cont_rec_asks_up_clause],
   described in the head of SimplifyLetContRecursiveUpClausesSpec.v. It also
   assumes [simplified_eliminator] at the readings of every state, the two
   claims of [let_cont_eliminators], [rebuild_let_cont_text]
   (SimplifyLetContRebuildCallsSpec.v) and [simplified_handler_made]
   (SimplifyLetContRecursiveRebuildCallsSpec.v).

   It follows no file of the compiler and writes out no function of the port. *)

From Stdlib Require Import ZArith List.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaValueSpec FlambdaSemanticsSpec FlambdaBindersSpec.
From OxCamlFlambda2Types Require Import FlambdaTypingEnv.
From Simplify Require Import Port_monad Kit_laws.
Require Simplify.Simplify_expr.
From Simplify.decl Require Continuation Downwards_acc Flambda
  Simplified_expr Upwards_acc.
From SimplifyAgainstModel Require Import FlambdaModelExitsSpec.
From SimplifyAgainstModel Require Import SimplifyExprInductionSpec
  SimplifyLetContRebuildCallsSpec SimplifyLetContRecursiveRebuildCallsSpec
  SimplifyLetContRecursiveUpClausesSpec.
(* The files of the states are imported last. *)
From SimplifyAgainstModel Require Import SimplifyStatesSpec
  SimplifyCodesDecl SimplifyReachedSpec SimplifyTextCallsSpec.
Import ListNotations.

Local Abbreviation DAt := Simplify.decl.Downwards_acc.t.
Local Abbreviation SEt := Simplify.decl.Simplified_expr.t.
Local Abbreviation UAt := Simplify.decl.Upwards_acc.t.
Local Abbreviation Kc := Simplify.decl.Continuation.t.
Local Abbreviation FlE := Simplify.decl.Flambda.Expr.t.

(* At the states of record, [up_case] holds at [is_let_cont_recursive] for
   every choice of data and of [asks_up] that give [let_cont_rec_data_of]
   and the clause at such a term. *)
Definition let_cont_rec_up_statement : Prop :=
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
    (* The theorem assumes the group [simplified_eliminator] and four claims. *)
    (forall s : ocaml_state, simplified_eliminator (Xs s)) ->
    let_cont_eliminators ->
    rebuild_let_cont_text ->
    simplified_handler_made ->
    (* The data of a recursive [Let_cont] give [let_cont_rec_data_of]. *)
    (forall (s : ocaml_state) (D_hs : continuation -> inner_data)
       (D_b : inner_data) (tenv : Typing_env.t)
       (handlers : list (continuation * continuation_handler))
       (body : FlambdaTermLanguage.expr) (se : SEt),
       let_cont_recursive_data (Wks s) D_hs D_b tenv handlers body se ->
       let_cont_rec_data_of (Xs s) D_hs D_b tenv handlers body se) ->
    (* At a recursive [Let_cont], [asks_up] gives the clause. *)
    (forall (s : ocaml_state) (uacc : UAt) (tenv : Typing_env.t) (se : SEt)
       (handlers_m : list (continuation * continuation_handler))
       (body_m : FlambdaTermLanguage.expr),
       asks_up s uacc tenv se (Let_cont_recursive handlers_m body_m) ->
       let_cont_rec_asks_up_clause St Rs Xs Ss Wks Us good covered answers_of
         answers_ok acc_ok asks_up s uacc tenv se handlers_m body_m) ->
    up_case St Rs Xs Ss Wks Us Ws Is good covered uses_of kept reads asks
      answers_of answers_ok asks_up acc_ok is_let_cont_recursive.
