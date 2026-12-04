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

(* THE WAY UP OF A RECURSIVE [Let_cont]: THE CASE OF THE INDUCTION OVER
   A TERM (SimplifyExprInductionSpec.v: [up_case] at
   [is_let_cont_recursive]), at the clauses of
   SimplifyLetContRecursiveUpClausesSpec.v. The statement only; the
   proof is in SimplifyLetContRecursiveUpProofs.v.

   WHAT IS STATED ([let_cont_rec_up_statement]), at the states of
   record. For every data of a recursive [Let_cont] that give
   [let_cont_rec_data_of] and every [asks_up] that gives, at a
   recursive [Let_cont], the clause [let_cont_rec_asks_up_clause] (at
   [asks_up] itself for the terms inside): where [rebuild_expr] at
   every fuel below [f] goes up rightly ([up_below]), [rebuild_expr]
   at [f] goes up rightly at the covered terms that are such a
   [Let_cont]. TO GO UP RIGHTLY ([up_at]) is of a run that returns:
   where the run of [rebuild_expr] RETURNS [out] at [s'], [out] and [s']
   are what a run of the [after_rebuild] given returns, at the same fuel
   of the run, from a state with [ok] that the state at which
   [rebuild_expr] is called stays to (that state or one after it), on a
   rebuilt expression and an accumulator of which [up_post] holds. The
   statement does not say that [rebuild_expr] called the
   [after_rebuild], nor how often. NOT SAID: that [rebuild_expr]
   returns; anything of a run that raises or is out of fuel.

   WHAT IS SHOWN, AND FROM WHAT. The term rebuilt is a recursive
   [Let_cont] of the group that the expression made reads as, around
   the rebuilt body. That it is a rebuilding of the [Let_cont] under
   the answers given is the model's rule of the way up of a
   recursive [Let_cont] ([let_cont_rec_rebuilt],
   FlambdaModelExitsSpec.v), applied to what the hypothesis of the
   induction says of the body under the answers inside and to what
   the clause of [asks_up] asks at the end. ONE BRANCH OF THE TEXT:
   one recursive group. WHAT THE CLAUSE OF [asks_up] TAKES is said in
   the head of SimplifyLetContRecursiveUpClausesSpec.v: above all the
   group that the expression made reads as with [handlers_rebuilt]
   of it, and the entries, TWO CONDITIONS TO BE DISCHARGED.

   THE PREMISES OF THE STATEMENT beside the data and the clause: the
   landed group [simplified_eliminator] at the readings of every
   state; FOUR CLAIMS, ASSUMED: [let_cont_eliminators] (two) and
   [rebuild_let_cont_text] of SimplifyLetContRebuildCallsSpec.v, and
   [simplified_handler_made] of
   SimplifyLetContRecursiveRebuildCallsSpec.v.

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
  SimplifyLetContRebuildCallsSpec SimplifyLetContRecursiveRebuildCallsSpec
  SimplifyLetContRecursiveUpClausesSpec.
(* The names of the states, last. *)
From SimplifyPortAgainstModel Require Import SimplifyStatesSpec
  SimplifyCodesDecl SimplifyReachedSpec SimplifyTextCallsSpec.
Import ListNotations.

Local Abbreviation DAt := SimplifyPort.decl.Downwards_acc.t.
Local Abbreviation SEt := SimplifyPort.decl.Simplified_expr.t.
Local Abbreviation UAt := SimplifyPort.decl.Upwards_acc.t.
Local Abbreviation Kc := SimplifyPort.decl.Continuation.t.
Local Abbreviation FlE := SimplifyPort.decl.Flambda.Expr.t.

(* THE WAY UP AT A RECURSIVE [Let_cont], at the states of record: for
   every data and [asks_up] that give the data and the clause at such
   a term, the premise [up_case] of the induction at
   [is_let_cont_recursive]. *)
Definition let_cont_rec_up_statement : Prop :=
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
    (* The landed group, and the four claims of the calls. *)
    (forall s : ocaml_state, simplified_eliminator (Xs s)) ->
    let_cont_eliminators ->
    rebuild_let_cont_text ->
    simplified_handler_made ->
    (* The data of a recursive [Let_cont] give [let_cont_rec_data_of]. *)
    (forall (s : ocaml_state) (D_hs : continuation -> inner_data)
       (D_b : inner_data) (tenv : Typing_env.t)
       (handlers : list (continuation * continuation_handler))
       (body : FlambdaModel.expr) (se : SEt),
       let_cont_recursive_data (Wks s) D_hs D_b tenv handlers body se ->
       let_cont_rec_data_of (Xs s) D_hs D_b tenv handlers body se) ->
    (* [asks_up] gives the clause. *)
    (forall (s : ocaml_state) (uacc : UAt) (tenv : Typing_env.t) (se : SEt)
       (handlers_m : list (continuation * continuation_handler))
       (body_m : FlambdaModel.expr),
       asks_up s uacc tenv se (Let_cont_recursive handlers_m body_m) ->
       let_cont_rec_asks_up_clause St Rs Xs Ss Wks Us good covered answers_of
         answers_ok acc_ok asks_up s uacc tenv se handlers_m body_m) ->
    up_case St Rs Xs Ss Wks Us Ws Is good covered uses_of kept reads asks
      answers_of answers_ok asks_up acc_ok is_let_cont_recursive.
