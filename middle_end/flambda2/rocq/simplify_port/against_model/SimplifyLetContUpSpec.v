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

(* THE WAY UP OF A [Let_cont] THAT IS NOT RECURSIVE: THE CASE OF THE
   INDUCTION OVER A TERM (SimplifyExprInductionSpec.v: [up_case] at
   [is_let_cont]), at the clauses of SimplifyLetContUpClausesSpec.v.
   The statement only; the proof is in SimplifyLetContUpProofs.v.

   WHAT IS STATED ([let_cont_up_statement]), at the states of record.
   For every data of a [Let_cont] that give [let_cont_data_of] and
   every [asks_up] that gives, at a [Let_cont] that is not recursive,
   the clause [let_cont_asks_up_clause] (at [asks_up] itself for the
   terms inside): where [rebuild_expr] at every fuel below [f] goes
   up rightly ([up_below]), [rebuild_expr] at [f] goes up rightly at
   the covered terms that are such a [Let_cont]. TO GO UP RIGHTLY
   ([up_at]) is of a run that returns: where the run of [rebuild_expr]
   RETURNS [out] at [s'], [out] and [s'] are what a run of the
   [after_rebuild] given returns, at the same fuel of the run, from a
   state with [ok] that the state at which [rebuild_expr] is called
   stays to (that state or one after it), on a rebuilt expression and an
   accumulator of which [up_post] holds. The statement does not say that
   [rebuild_expr] called the [after_rebuild], nor how often. NOT SAID:
   that [rebuild_expr] returns; anything of a run that raises or is out
   of fuel; anything of the recursive [Let_cont].

   WHAT IS SHOWN, AND FROM WHAT. The term rebuilt is the rebuilt body.
   That it is a rebuilding of the [Let_cont] under the answers given
   is the model's rule of a [Let_cont] gone
   ([let_cont_through_rebuilt], FlambdaModelExitsSpec.v), applied to
   what the hypothesis of the induction says of the body under the
   answers through the handler. ONE BRANCH OF THE TEXT: one handler
   with the mark "a single inlinable use", and a count of zero of the
   continuation in the rebuilt body. WHAT THE CLAUSE OF [asks_up]
   TAKES is said in the head of SimplifyLetContUpClausesSpec.v: above
   all the reading of the accumulator in which the text has entered
   the rebuilt handler, A CONDITION TO BE DISCHARGED.

   THE PREMISES OF THE STATEMENT beside the data and the clause: the
   landed group [simplified_eliminator] at the readings of every
   state; TWO CLAIMS, ASSUMED ([let_cont_eliminators]) and A CLAIM,
   ASSUMED ([rebuild_let_cont_text]), of
   SimplifyLetContRebuildCallsSpec.v.

   This file follows no file of the compiler: it names functions of
   the Rocq text of Simplify and writes out none of them. *)

From Stdlib Require Import ZArith List.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaValueSpec FlambdaSemanticsSpec FlambdaBindersSpec.
From OxCamlFlambda2Types Require Import FlambdaTypingEnv.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.Simplify_expr.
From SimplifyPort.decl Require Continuation Downwards_acc Flambda
  Simplified_expr Upwards_acc.
From SimplifyPortAgainstModel Require Import FlambdaModelExitsSpec.
From SimplifyPortAgainstModel Require Import SimplifyExprInductionSpec
  SimplifyLetContRebuildCallsSpec SimplifyLetContUpClausesSpec.
(* The names of the states, last. *)
From SimplifyPortAgainstModel Require Import SimplifyStatesSpec
  SimplifyCodesDecl SimplifyReachedSpec SimplifyTextCallsSpec.
Import ListNotations.

Local Abbreviation DAt := SimplifyPort.decl.Downwards_acc.t.
Local Abbreviation SEt := SimplifyPort.decl.Simplified_expr.t.
Local Abbreviation UAt := SimplifyPort.decl.Upwards_acc.t.
Local Abbreviation Kc := SimplifyPort.decl.Continuation.t.
Local Abbreviation FlE := SimplifyPort.decl.Flambda.Expr.t.

(* THE WAY UP AT A [Let_cont] THAT IS NOT RECURSIVE, at the states of
   record: for every data of a [Let_cont] that give [let_cont_data_of]
   and every [asks_up] that gives the clause at such a term, the
   premise [up_case] of the induction at [is_let_cont]. *)
Definition let_cont_up_statement : Prop :=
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
    (* The landed group, and the three claims of the calls. *)
    (forall s : ocaml_state, simplified_eliminator (Xs s)) ->
    let_cont_eliminators ->
    rebuild_let_cont_text ->
    (* The data of a [Let_cont] give [let_cont_data_of]. *)
    (forall (s : ocaml_state) (D_h D_b : inner_data) (tenv : Typing_env.t)
       (k : continuation) (h : continuation_handler)
       (body : FlambdaModel.expr) (se : SEt),
       let_cont_data (Wks s) D_h D_b tenv k h body se ->
       let_cont_data_of (Xs s) D_h D_b tenv k h body se) ->
    (* [asks_up] gives the clause. *)
    (forall (s : ocaml_state) (uacc : UAt) (tenv : Typing_env.t) (se : SEt)
       (k_m : continuation) (h_m : continuation_handler)
       (body_m : FlambdaModel.expr),
       asks_up s uacc tenv se (Let_cont_non_recursive k_m h_m body_m) ->
       let_cont_asks_up_clause St Rs Xs Ss Wks Us good covered answers_of
         answers_ok acc_ok asks_up s uacc tenv se k_m h_m body_m) ->
    up_case St Rs Xs Ss Wks Us Ws Is good covered uses_of kept reads asks
      answers_of answers_ok asks_up acc_ok is_let_cont.
