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

(* THE WAY DOWN OF A RECURSIVE [Let_cont], AT THE ONE CHOICE OF THE
   INDUCTION OVER A TERM (SimplifyExprCorrectSpec.v): the premise
   [correct_down_case] at [is_let_cont_recursive], from the theorem
   of the case ([let_cont_rec_down],
   SimplifyLetContRecursiveDownProofs.v). The statement only; the
   proof is in SimplifyLetContRecursiveCorrectProofs.v.

   WHAT THE CHOICE GIVES: its arms of the recursive [Let_cont] on the
   way down are the clauses of the case ([let_cont_rec_reads_clause],
   [let_cont_rec_asks_clause] of
   SimplifyLetContRecursiveClausesSpec.v), so the premises of the
   theorem on [reads] and [asks] hold at the choice.

   WHAT THE STATEMENT STILL TAKES, the other premises of the theorem:
   the reading of a continuation follows the states
   ([reading_follows]); TWO CLAIMS, ASSUMED ([let_cont_rec_text] of
   SimplifyLetContRecursiveDownSpec.v;
   [create_recursive_answers_constructor] of
   SimplifyLetContRecursiveCallsSpec.v).

   WHAT THE CLAUSE OF [asks] ASKS AND NOTHING SHOWS is in the head of
   SimplifyLetContRecursiveClausesSpec.v: the four conditions that
   select the branch, no use at the outer call, every fact of the
   states along the path, the environment of each handler and the
   entries of the group, the readings of the model, and the data of
   the [Let_cont] at the end.

   ONE BRANCH. The data of a recursive [Let_cont] at this choice are
   [let_cont_rec_data_of] (SimplifyLetContRecursiveUpClausesSpec.v):
   the simplified expression is of ONE RECURSIVE GROUP and the rest.
   The clause of [asks] asks them of the expression made at the end
   of the way down. A [Let_cont] whose handlers simplified the
   compiler sorts into several groups, or into a group that is not
   recursive, is not covered.

   THE WAY UP of a recursive [Let_cont] at the choice is in
   SimplifyLetContRecursiveUpCorrectSpec.v.

   This file follows no file of the compiler. *)

From Stdlib Require Import List.
From OxCamlFlambda2 Require FlambdaModel.
From SimplifyPort Require Import Port_monad Kit_laws.
From SimplifyPortAgainstModel Require SimplifyExprStateLawsSpec
  SimplifyLetContRecursiveCallsSpec SimplifyLetContRecursiveDownSpec.
From SimplifyPortAgainstModel Require SimplifyLetStaticCaseSpec
  SimplifyExprInlineUseReadingsSpec.
From SimplifyPortAgainstModel Require Export SimplifyExprCorrectSpec.

(* THE WAY DOWN, at the choice. *)
Definition simplify_let_cont_recursive_down_correct_statement : Prop :=
  forall (starts : run_start -> Prop) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings)
    (Ss : ocaml_state -> switch_readings)
    (Gs : ocaml_state -> SimplifyLetStaticCaseSpec.static_readings)
    (Us : ocaml_state -> up_readings) (Ws : ocaml_state -> rewrite_readings)
    (Is : ocaml_state -> inline_readings)
    (Iu :
       ocaml_state -> SimplifyExprInlineUseReadingsSpec.inline_use_readings)
    (good : good_type),
    SimplifyExprStateLawsSpec.reading_follows (record_states starts)
      (fun s => cont_of (Xs s)) ->
    SimplifyLetContRecursiveDownSpec.let_cont_rec_text
      (record_states starts) ->
    SimplifyLetContRecursiveCallsSpec.create_recursive_answers_constructor ->
    correct_down_case starts Rs Xs Ss Gs Us Ws Is Iu good
      is_let_cont_recursive.
