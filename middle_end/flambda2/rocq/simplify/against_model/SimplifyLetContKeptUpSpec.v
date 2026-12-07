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

(* This file states the way up of a [Let_cont] that is not recursive and
   whose handler is kept: the handler does not have the mark "a single
   inlinable use", and [rebuild_expr], through [rebuild_let_cont], makes the
   [Let_cont] again. This is the case [up_case] at [is_let_cont] of the
   induction over a term, at the clauses of SimplifyLetContKeptUpClausesSpec.v;
   the proofs are in SimplifyLetContKeptUpProofs.v. README.md explains the
   terms reading, model, Rocq text of Simplify, the way up, the induction over
   a term and the states of record.

   [let_cont_kept_up_run_statement] is about one run of [rebuild_expr].
   [let_cont_kept_up_statement] gives [up_case] from it, assuming that the
   data of every [Let_cont] that is not recursive are of the kept form
   ([let_cont_kept_data_of]). It is [let_cont_up_statement]
   (SimplifyLetContUpSpec.v) with the kept form in place of the inlined one.
   A choice with several forms of [Let_cont] can use the statement of one
   run for the kept form. The rebuilt term is a rebuilding of the [Let_cont]
   by the model's rule [let_cont_kept_rebuilt_statement]
   (FlambdaModelExitsSpec.v).

   Both statements assume [simplified_eliminator] at the readings of every
   state, the claims [let_cont_eliminators] and [rebuild_let_cont_text] of
   SimplifyLetContRebuildCallsSpec.v, and [answers_ok_gives_kept] below.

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
  SimplifyLetContUpClausesSpec SimplifyLetContKeptUpClausesSpec.
(* The names of the states, last. *)
From SimplifyAgainstModel Require Import SimplifyStatesSpec
  SimplifyCodesDecl SimplifyReachedSpec SimplifyTextCallsSpec.
Import ListNotations.

Local Abbreviation DAt := Simplify.decl.Downwards_acc.t.
Local Abbreviation SEt := Simplify.decl.Simplified_expr.t.
Local Abbreviation UAt := Simplify.decl.Upwards_acc.t.
Local Abbreviation REt := Simplify.decl.Rebuilt_expr.t.
Local Abbreviation Kc := Simplify.decl.Continuation.t.
Local Abbreviation FlE := Simplify.decl.Flambda.Expr.t.

(* [answers_ok] of a [Let_cont] that is not recursive gives [answers_avoid] of
   its continuation and [answers_stable] of its handler's parameters, two
   premises of [let_cont_kept_rebuilt_statement]. *)
Definition answers_ok_gives_kept
    (answers_ok : FlambdaTermLanguage.expr -> answers -> Prop) : Prop :=
  forall (k : continuation) (h : continuation_handler)
    (body : FlambdaTermLanguage.expr) (after : answers),
    answers_ok (Let_cont_non_recursive k h body) after ->
    answers_avoid k after /\ answers_stable (handler_params h) after.

(* One run, at the states of record. Under the premises below, if the run of
   [rebuild_expr f] at fuel [n] from [s] returns [out] at [s'], then there are
   a state [s1] with [ok] that comes after [s], and [re] and [uacc1] of which
   [up_post] holds at [s1], such that the run of [after_rebuild re uacc1] at
   fuel [n] from [s1] returns [out] at [s']. *)
Definition let_cont_kept_up_run_statement : Prop :=
  forall (starts : run_start -> Prop) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings)
    (Ss : ocaml_state -> switch_readings) (Wks : ocaml_state -> in_work)
    (Us : ocaml_state -> up_readings)
    (Ws : ocaml_state -> rewrite_readings)
    (Is : ocaml_state -> inline_readings) (good : good_type)
    (covered : FlambdaTermLanguage.expr -> Prop) (answers_of : answers_of_type)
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
    forall f : fuel,
      up_below St Rs Xs Ss Wks Us Ws Is good covered answers_of answers_ok
        asks_up acc_ok f ->
      forall (w : up_world) (se : SEt) (uacc : UAt)
        (after_rebuild : Simplify.decl.Simplify_common.after_rebuild)
        (n : nat) (s : ocaml_state) (out : REt * UAt) (s' : ocaml_state)
        (k_m : continuation) (hp : list variable) (hmd : handler_metadata)
        (hterm body_m : FlambdaTermLanguage.expr),
        ok St s ->
        held St s (se, uacc) ->
        uw_term w = Let_cont_non_recursive k_m (Handler hp hmd hterm) body_m ->
        let_cont_kept_data_of (Xs s) good
          (term_data (Rs s) (Xs s) (Ss s) (Wks s) good hterm)
          (term_data (Rs s) (Xs s) (Ss s) (Wks s) good body_m) (uw_tenv w)
          k_m (Handler hp hmd hterm) body_m se ->
        let_cont_kept_asks_up_clause St Rs Xs Ss Wks Us good covered
          answers_of answers_ok acc_ok asks_up s uacc (uw_tenv w) se k_m
          (Handler hp hmd hterm) body_m ->
        acc_ok s uacc ->
        answers_of s uacc (uw_tenv w) (uw_after w) ->
        answers_ok (uw_term w) (uw_after w) ->
        uacc_names (Xs s) (Us s) uacc (uw_names w) ->
        run
          (Simplify.Simplify_expr.rebuild_expr f se uacc after_rebuild)
          n s
        = Returned out s' ->
        exists (s1 : ocaml_state) (re : REt) (uacc1 : UAt),
          ok St s1
          /\ stays St s s1
          /\ up_post St Xs Us good acc_ok w s se uacc s1 re uacc1
          /\ run (after_rebuild re uacc1) n s1 = Returned out s'.

(* The premise [up_case] of the induction holds at [is_let_cont], at the
   states of record, if the data of every [Let_cont] give
   [let_cont_kept_data_of] and [asks_up] gives
   [let_cont_kept_asks_up_clause]. *)
Definition let_cont_kept_up_statement : Prop :=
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
    (* The data of a [Let_cont] give [let_cont_kept_data_of]. *)
    (forall (s : ocaml_state) (D_h D_b : inner_data) (tenv : Typing_env.t)
       (k : continuation) (h : continuation_handler)
       (body : FlambdaTermLanguage.expr) (se : SEt),
       let_cont_data (Wks s) D_h D_b tenv k h body se ->
       let_cont_kept_data_of (Xs s) good D_h D_b tenv k h body se) ->
    (* [asks_up] gives the clause. *)
    (forall (s : ocaml_state) (uacc : UAt) (tenv : Typing_env.t) (se : SEt)
       (k_m : continuation) (h_m : continuation_handler)
       (body_m : FlambdaTermLanguage.expr),
       asks_up s uacc tenv se (Let_cont_non_recursive k_m h_m body_m) ->
       let_cont_kept_asks_up_clause St Rs Xs Ss Wks Us good covered
         answers_of answers_ok acc_ok asks_up s uacc tenv se k_m h_m body_m) ->
    up_case St Rs Xs Ss Wks Us Ws Is good covered uses_of kept reads asks
      answers_of answers_ok asks_up acc_ok is_let_cont.
