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

(* [the_answers_ok] OF A RECURSIVE [Let_cont] GOES INSIDE, AT THE ONE
   CHOICE OF THE INDUCTION OVER A TERM (SimplifyExprCorrectBaseSpec.v):
   a statement for four of the conditions that the clause of
   [asks_up] of a recursive [Let_cont] asks
   (SimplifyLetContRecursiveUpClausesSpec.v). The statement only; the
   proof is in SimplifyLetContRecursiveAnswersProofs.v.

   WHAT IS STATED ([let_cont_rec_answers_ok_inside_statement]). Where
   [the_answers_ok] holds of a recursive [Let_cont] under some
   answers:
   - the answers avoid each continuation of the group
     ([answers_avoid]);
   - the answers are stable in the parameters of each handler of the
     group ([answers_stable]);
   - [the_answers_ok] holds of the term of each handler, and of the
     body, UNDER THE ANSWERS INSIDE ([rec_answers_inside]: those
     answers but for the exits by the continuations of the group,
     where the rebuilt term leaves as the term does).
   No premise beside [the_answers_ok] of the [Let_cont]. From the
   landed [answers_same_among_stable_statement] and
   [answers_same_among_avoid_statement] (FlambdaModelExitsSpec.v):
   [the_answers_ok] of this choice says that the answers avoid every
   continuation that the term binds, at its top or inside.

   This file follows no file of the compiler. *)

From Stdlib Require Import List.
From OxCamlFlambda2 Require FlambdaModel FlambdaMapSpec.
From SimplifyPort Require Import Port_monad Kit_laws.
From SimplifyPortAgainstModel Require FlambdaModelExitsSpec
  SimplifyLetContRecursiveUpClausesSpec.
From SimplifyPortAgainstModel Require Export SimplifyExprCorrectSpec.

(* [the_answers_ok] GOES INSIDE a recursive [Let_cont]. *)
Definition let_cont_rec_answers_ok_inside_statement : Prop :=
  forall
    (hs : list (FlambdaModel.continuation * FlambdaModel.continuation_handler))
    (b : FlambdaModel.expr) (after : FlambdaModelExitsSpec.answers),
    the_answers_ok (FlambdaModel.Let_cont_recursive hs b) after ->
    (forall k : FlambdaModel.continuation,
       FlambdaMapSpec.lookup k hs <> None ->
       FlambdaModelExitsSpec.answers_avoid k after)
    /\ (forall (k : FlambdaModel.continuation)
       (params : list FlambdaModel.variable)
       (md : FlambdaModel.handler_metadata) (h : FlambdaModel.expr),
       In (k, FlambdaModel.Handler params md h) hs ->
       FlambdaModelExitsSpec.answers_stable params after
       /\ the_answers_ok h
            (SimplifyLetContRecursiveUpClausesSpec.rec_answers_inside hs
               after))
    /\ the_answers_ok b
         (SimplifyLetContRecursiveUpClausesSpec.rec_answers_inside hs after).
