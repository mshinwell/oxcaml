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
   EXTRA PARAMETERS: THE CASE OF THE INDUCTION OVER A TERM
   (SimplifyExprInductionSpec.v), at the clauses of
   SimplifyLetContKeptExtraUpClausesSpec.v. The statements only; the
   proofs are in SimplifyLetContKeptExtraUpProofs.v.

   WHAT IS STATED, at the states of record.
   1. ONE RUN ([let_cont_kept_extra_up_run_statement]): the
      statement of one run of SimplifyLetContKeptUpSpec.v with the
      data [let_cont_kept_extra_data_of] and the clause
      [let_cont_kept_extra_asks_up_clause] in the places of those of
      the kept form.
   2. THE PREMISE [up_case] OF THE INDUCTION AT [is_let_cont]
      ([let_cont_extra_both_up_statement]): for every data of a
      [Let_cont] that give the inlined form ([let_cont_data_of]) or
      [let_cont_kept_extra_data_of], and every [asks_up] that gives
      the two clauses at such a term. It is
      [let_cont_both_up_statement] of SimplifyLetContBothUpSpec.v
      with the second form changed. From 1 and from the run of the
      inlined form ([let_cont_up_run]).
   NOT SAID: that [rebuild_expr] returns; anything of a run that
   raises or is out of fuel.

   WHAT IS SHOWN, AND FROM WHAT. The term rebuilt is the [Let_cont]
   that the text makes, as the clause says that it reads. That it is
   a rebuilding of the [Let_cont] of the term under the answers given
   is the model's rule of a [Let_cont] whose handler loses parameters
   and gains extra ones ([let_cont_masked_rebuilt],
   FlambdaModelLetContExtraMaskedSpec.v), applied to: what the
   hypothesis of the induction says of the body under the answers of
   the body; what the clause asks at the rebuilding of the body and
   at the end; and that the answers avoid the continuation. WHAT THE
   CLAUSE TAKES is said in the head of
   SimplifyLetContKeptExtraUpClausesSpec.v: CONDITIONS TO BE
   DISCHARGED.

   THE ONE CHOICE (SimplifyExprCorrectSpec.v) DOES NOT HAVE THIS
   FORM: its data of a [Let_cont] that is not recursive are the
   inlined form or the kept form. Because the kept data give these
   data, 2 is the case of a choice whose [asks_up] gives the inlined
   clause and this one.

   THE PREMISES OF THE TWO STATEMENTS beside the data and the clause:
   those of the kept form (the landed group [simplified_eliminator]
   at the readings of every state; the two claims
   [let_cont_eliminators] and the claim [rebuild_let_cont_text] of
   SimplifyLetContRebuildCallsSpec.v, each assumed), and
   [answers_ok_gives_avoid] in the place of [answers_ok_gives_kept]:
   [answers_ok] of such a [Let_cont] gives that the answers avoid
   its continuation. That the answers are stable at the parameters
   with the extra parameters is no premise: the clause asks it.

   This file follows no file of the compiler: it names functions of
   the Rocq text of Simplify and writes out none of them. *)

From Stdlib Require Import ZArith List.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaValueSpec FlambdaSemanticsSpec FlambdaExitWorldSpec
  FlambdaBindersSpec.
From OxCamlFlambda2Types Require Import FlambdaTypingEnv.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.Simplify_expr.
From SimplifyPort.decl Require Continuation Downwards_acc Flambda
  Rebuilt_expr Simplified_expr Simplify_common Upwards_acc.
From SimplifyPortAgainstModel Require Import FlambdaModelExitsSpec
  FlambdaModelLetContExtraSpec FlambdaModelLetContExtraMaskedSpec.
From SimplifyPortAgainstModel Require Import SimplifyExprInductionSpec
  SimplifyLetContRebuildCallsSpec SimplifyLetContKeptRebuildCallsSpec
  SimplifyLetContUpClausesSpec SimplifyLetContKeptUpClausesSpec
  SimplifyLetContKeptExtraUpClausesSpec.
(* The names of the states, last. *)
From SimplifyPortAgainstModel Require Import SimplifyStatesSpec
  SimplifyCodesDecl SimplifyReachedSpec SimplifyTextCallsSpec.
Import ListNotations.

Local Abbreviation DAt := SimplifyPort.decl.Downwards_acc.t.
Local Abbreviation SEt := SimplifyPort.decl.Simplified_expr.t.
Local Abbreviation UAt := SimplifyPort.decl.Upwards_acc.t.
Local Abbreviation REt := SimplifyPort.decl.Rebuilt_expr.t.
Local Abbreviation Kc := SimplifyPort.decl.Continuation.t.
Local Abbreviation FlE := SimplifyPort.decl.Flambda.Expr.t.

(* WHAT [answers_ok] OF A [Let_cont] THAT IS NOT RECURSIVE GIVES, A
   PREMISE OF THE TWO STATEMENTS: the answers avoid its continuation
   (a premise of the model's rule). That they are stable in the
   parameters with the extra parameters is asked by the clause. *)
Definition answers_ok_gives_avoid
    (answers_ok : FlambdaModel.expr -> answers -> Prop) : Prop :=
  forall (k : continuation) (h : continuation_handler)
    (body : FlambdaModel.expr) (after : answers),
    answers_ok (Let_cont_non_recursive k h body) after ->
    answers_avoid k after.

(* ONE RUN OF THE WAY UP AT A [Let_cont] THAT IS KEPT, WITH EXTRA
   PARAMETERS, at the states of record:
   [let_cont_kept_up_run_statement] of SimplifyLetContKeptUpSpec.v,
   with the data [let_cont_kept_extra_data_of], the clause
   [let_cont_kept_extra_asks_up_clause] and the premise
   [answers_ok_gives_avoid] in the places of those of the kept
   form. *)
Definition let_cont_kept_extra_up_run_statement : Prop :=
  forall (starts : run_start -> Prop) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings)
    (Ss : ocaml_state -> switch_readings) (Wks : ocaml_state -> in_work)
    (Us : ocaml_state -> up_readings)
    (Ws : ocaml_state -> rewrite_readings)
    (Is : ocaml_state -> inline_readings) (good : good_type)
    (covered : FlambdaModel.expr -> Prop) (answers_of : answers_of_type)
    (answers_ok : FlambdaModel.expr -> answers -> Prop)
    (asks_up :
       ocaml_state -> UAt -> Typing_env.t -> SEt -> FlambdaModel.expr ->
       Prop)
    (acc_ok : ocaml_state -> UAt -> Prop),
    let St := record_states starts in
    (forall s : ocaml_state, simplified_eliminator (Xs s)) ->
    let_cont_eliminators ->
    rebuild_let_cont_text ->
    answers_ok_gives_avoid answers_ok ->
    forall f : fuel,
      up_below St Rs Xs Ss Wks Us Ws Is good covered answers_of answers_ok
        asks_up acc_ok f ->
      forall (w : up_world) (se : SEt) (uacc : UAt)
        (after_rebuild : SimplifyPort.decl.Simplify_common.after_rebuild)
        (n : nat) (s : ocaml_state) (out : REt * UAt) (s' : ocaml_state)
        (k_m : continuation) (hp : list variable) (hmd : handler_metadata)
        (hterm body_m : FlambdaModel.expr),
        ok St s ->
        held St s (se, uacc) ->
        uw_term w = Let_cont_non_recursive k_m (Handler hp hmd hterm) body_m ->
        let_cont_kept_extra_data_of (Xs s)
          (term_data (Rs s) (Xs s) (Ss s) (Wks s) good hterm)
          (term_data (Rs s) (Xs s) (Ss s) (Wks s) good body_m) (uw_tenv w)
          k_m se ->
        let_cont_kept_extra_asks_up_clause St Rs Xs Ss Wks Us good covered
          answers_of answers_ok acc_ok asks_up s uacc (uw_tenv w) se k_m
          (Handler hp hmd hterm) body_m ->
        acc_ok s uacc ->
        answers_of s uacc (uw_tenv w) (uw_after w) ->
        answers_ok (uw_term w) (uw_after w) ->
        uacc_names (Xs s) (Us s) uacc (uw_names w) ->
        run
          (SimplifyPort.Simplify_expr.rebuild_expr f se uacc after_rebuild)
          n s
        = Returned out s' ->
        exists (s1 : ocaml_state) (re : REt) (uacc1 : UAt),
          ok St s1
          /\ stays St s s1
          /\ up_post St Xs Us good acc_ok w s se uacc s1 re uacc1
          /\ run (after_rebuild re uacc1) n s1 = Returned out s'.

(* THE WAY UP AT A [Let_cont] THAT IS NOT RECURSIVE, WHERE THE DATA OF
   SUCH A [Let_cont] GIVE THE INLINED FORM OR THE KEPT FORM WITH EXTRA
   PARAMETERS, at the states of record: for every data of a
   [Let_cont] that give [let_cont_data_of] or
   [let_cont_kept_extra_data_of], and every [asks_up] that gives the
   two clauses at such a term, the premise [up_case] of the induction
   at [is_let_cont]. It is [let_cont_both_up_statement] of
   SimplifyLetContBothUpSpec.v with the second form changed. *)
Definition let_cont_extra_both_up_statement : Prop :=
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
    answers_ok_gives_avoid answers_ok ->
    (* The data of a [Let_cont] give one of the two forms. *)
    (forall (s : ocaml_state) (D_h D_b : inner_data) (tenv : Typing_env.t)
       (k : continuation) (h : continuation_handler)
       (body : FlambdaModel.expr) (se : SEt),
       let_cont_data (Wks s) D_h D_b tenv k h body se ->
       let_cont_data_of (Xs s) D_h D_b tenv k h body se
       \/ let_cont_kept_extra_data_of (Xs s) D_h D_b tenv k se) ->
    (* [asks_up] gives the two clauses. *)
    (forall (s : ocaml_state) (uacc : UAt) (tenv : Typing_env.t) (se : SEt)
       (k_m : continuation) (h_m : continuation_handler)
       (body_m : FlambdaModel.expr),
       asks_up s uacc tenv se (Let_cont_non_recursive k_m h_m body_m) ->
       let_cont_asks_up_clause St Rs Xs Ss Wks Us good covered answers_of
         answers_ok acc_ok asks_up s uacc tenv se k_m h_m body_m
       /\ let_cont_kept_extra_asks_up_clause St Rs Xs Ss Wks Us good covered
            answers_of answers_ok acc_ok asks_up s uacc tenv se k_m h_m
            body_m) ->
    up_case St Rs Xs Ss Wks Us Ws Is good covered uses_of kept reads asks
      answers_of answers_ok asks_up acc_ok is_let_cont.
