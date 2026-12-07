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

(* The statements here, proved in SimplifyLetContBothUpProofs.v, are about
   the way up through [rebuild_expr] at a [Let_cont] that is not recursive.
   The second gives the case of the induction over a term
   (SimplifyExprInductionSpec.v) for a choice in which the data of such a
   [Let_cont] have one of two forms: the inlined form [let_cont_data_of]
   (SimplifyLetContUpClausesSpec.v), where the handler has the mark "a single
   inlinable use", or the kept form [let_cont_kept_data_of]
   (SimplifyLetContKeptUpClausesSpec.v), where it does not.

   Both statements assume [simplified_eliminator] at every state and the
   claims [let_cont_eliminators] and [rebuild_let_cont_text]
   (SimplifyLetContRebuildCallsSpec.v). The induction case also assumes
   [answers_ok_gives_kept]: the answers avoid the bound continuation and are
   stable in the handler's parameters. It asks both clauses of [asks_up];
   they can hold together, since the inlined clause constrains a reading of
   the simplified expression only where its handler has the mark, and the
   kept clause only where it does not.

   README.md explains the terms reading, the way up, the induction over a
   term and the states of record. This file follows no file of the
   compiler. *)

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
  SimplifyLetContKeptUpSpec.
(* The files that give the names of the states come last. *)
From SimplifyAgainstModel Require Import SimplifyStatesSpec
  SimplifyCodesDecl SimplifyReachedSpec SimplifyTextCallsSpec.
Import ListNotations.

Local Abbreviation DAt := Simplify.decl.Downwards_acc.t.
Local Abbreviation SEt := Simplify.decl.Simplified_expr.t.
Local Abbreviation UAt := Simplify.decl.Upwards_acc.t.
Local Abbreviation REt := Simplify.decl.Rebuilt_expr.t.
Local Abbreviation Kc := Simplify.decl.Continuation.t.
Local Abbreviation FlE := Simplify.decl.Flambda.Expr.t.

(* One run of the way up at a [Let_cont] of the inlined form: where
   [rebuild_expr] returns, the [after_rebuild] given returns the same at the
   same fuel from a later state with [ok], on a result where [up_post] holds. *)
Definition let_cont_up_run_statement : Prop :=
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
        let_cont_data_of (Xs s)
          (term_data (Rs s) (Xs s) (Ss s) (Wks s) good hterm)
          (term_data (Rs s) (Xs s) (Ss s) (Wks s) good body_m) (uw_tenv w)
          k_m (Handler hp hmd hterm) body_m se ->
        let_cont_asks_up_clause St Rs Xs Ss Wks Us good covered answers_of
          answers_ok acc_ok asks_up s uacc (uw_tenv w) se k_m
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

(* The premise [up_case] of the induction at [is_let_cont], at the states of
   record, for data of a [Let_cont] of either form and an [asks_up] that gives
   both clauses at such a term. *)
Definition let_cont_both_up_statement : Prop :=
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
    (* The data of a [Let_cont] have one of the two forms. *)
    (forall (s : ocaml_state) (D_h D_b : inner_data) (tenv : Typing_env.t)
       (k : continuation) (h : continuation_handler)
       (body : FlambdaTermLanguage.expr) (se : SEt),
       let_cont_data (Wks s) D_h D_b tenv k h body se ->
       let_cont_data_of (Xs s) D_h D_b tenv k h body se
       \/ let_cont_kept_data_of (Xs s) good D_h D_b tenv k h body se) ->
    (* [asks_up] gives both clauses. *)
    (forall (s : ocaml_state) (uacc : UAt) (tenv : Typing_env.t) (se : SEt)
       (k_m : continuation) (h_m : continuation_handler)
       (body_m : FlambdaTermLanguage.expr),
       asks_up s uacc tenv se (Let_cont_non_recursive k_m h_m body_m) ->
       let_cont_asks_up_clause St Rs Xs Ss Wks Us good covered answers_of
         answers_ok acc_ok asks_up s uacc tenv se k_m h_m body_m
       /\ let_cont_kept_asks_up_clause St Rs Xs Ss Wks Us good covered
            answers_of answers_ok acc_ok asks_up s uacc tenv se k_m h_m
            body_m) ->
    up_case St Rs Xs Ss Wks Us Ws Is good covered uses_of kept reads asks
      answers_of answers_ok asks_up acc_ok is_let_cont.
