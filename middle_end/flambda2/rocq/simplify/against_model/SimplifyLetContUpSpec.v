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

(* [let_cont_up_statement], proved in SimplifyLetContUpProofs.v, is the case
   of the induction over a term (SimplifyExprInductionSpec.v) for the way up
   at a [Let_cont] that is not recursive: [up_case] at [is_let_cont], at the
   states of record. README.md explains these terms, [ok] and covered.

   It concludes that if [rebuild_expr] satisfies [up_at] at every fuel below
   [f] ([up_below]), it satisfies [up_at] at [f] on the covered terms that are
   such a [Let_cont]. [up_at] says: if a run of [rebuild_expr] starts in an
   [ok] state where [up_pre] holds and returns [out] at [s'], then some later
   [ok] state, rebuilt expression and accumulator satisfy [up_post], and from
   that state the [after_rebuild] given, on those arguments and at the same
   fuel, returns [out] at [s'].

   It assumes [simplified_eliminator] at the readings of every state
   (SimplifyExprFormsSpec.v), the claims [let_cont_eliminators] and
   [rebuild_let_cont_text] (SimplifyLetContRebuildCallsSpec.v), that the data
   of a [Let_cont] imply [let_cont_data_of], and that [asks_up] at such a
   [Let_cont] implies [let_cont_asks_up_clause]. In
   SimplifyLetContUpClausesSpec.v, [let_cont_data_of] requires one handler
   marked as having a single inlinable use, and the clause requires that,
   after the body is rebuilt, the count of the continuation in the body's
   accumulator be zero where the counting calls return ([count_zero_at]). The
   clause also asks that the accumulator in which the text has entered the
   rebuilt handler be related to the answers through the handler
   ([answers_through]). This file follows no file of the compiler. *)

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
  SimplifyLetContRebuildCallsSpec SimplifyLetContUpClausesSpec.
(* The names of the states are imported last. *)
From SimplifyAgainstModel Require Import SimplifyStatesSpec
  SimplifyCodesDecl SimplifyReachedSpec SimplifyTextCallsSpec.
Import ListNotations.

Local Abbreviation DAt := Simplify.decl.Downwards_acc.t.
Local Abbreviation SEt := Simplify.decl.Simplified_expr.t.
Local Abbreviation UAt := Simplify.decl.Upwards_acc.t.
Local Abbreviation Kc := Simplify.decl.Continuation.t.
Local Abbreviation FlE := Simplify.decl.Flambda.Expr.t.

(* [up_case] at [is_let_cont], at the states of record, given that the data
   of a [Let_cont] imply [let_cont_data_of] and that [asks_up] at a
   [Let_cont] that is not recursive implies [let_cont_asks_up_clause]. *)
Definition let_cont_up_statement : Prop :=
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
    (* The group [simplified_eliminator] and the three assumed claims. *)
    (forall s : ocaml_state, simplified_eliminator (Xs s)) ->
    let_cont_eliminators ->
    rebuild_let_cont_text ->
    (* At every state, the data of a [Let_cont] imply [let_cont_data_of]. *)
    (forall (s : ocaml_state) (D_h D_b : inner_data) (tenv : Typing_env.t)
       (k : continuation) (h : continuation_handler)
       (body : FlambdaTermLanguage.expr) (se : SEt),
       let_cont_data (Wks s) D_h D_b tenv k h body se ->
       let_cont_data_of (Xs s) D_h D_b tenv k h body se) ->
    (* At a [Let_cont] that is not recursive, [asks_up] implies the clause. *)
    (forall (s : ocaml_state) (uacc : UAt) (tenv : Typing_env.t) (se : SEt)
       (k_m : continuation) (h_m : continuation_handler)
       (body_m : FlambdaTermLanguage.expr),
       asks_up s uacc tenv se (Let_cont_non_recursive k_m h_m body_m) ->
       let_cont_asks_up_clause St Rs Xs Ss Wks Us good covered answers_of
         answers_ok acc_ok asks_up s uacc tenv se k_m h_m body_m) ->
    up_case St Rs Xs Ss Wks Us Ws Is good covered uses_of kept reads asks
      answers_of answers_ok asks_up acc_ok is_let_cont.
