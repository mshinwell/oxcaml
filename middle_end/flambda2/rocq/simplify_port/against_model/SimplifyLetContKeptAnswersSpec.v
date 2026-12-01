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

(* [the_answers_ok] OF THE ONE CHOICE (SimplifyExprCorrectBaseSpec.v)
   AT A [Let_cont] THAT IS NOT RECURSIVE AND IS KEPT. Two statements;
   the proofs are in SimplifyLetContKeptAnswersProofs.v.
   - [the_answers_ok_gives_kept_statement]: the premise
     [answers_ok_gives_kept] of the case (SimplifyLetContKeptUpSpec.v)
     holds of [the_answers_ok]: the answers avoid the continuation of
     the [Let_cont] and are stable in the parameters of its handler.
     Both are parts of [the_answers_ok] of the [Let_cont].
   - [let_cont_kept_answers_ok_inside_statement]: [the_answers_ok] of
     the [Let_cont] under some answers gives, at every mask,
     [the_answers_ok] of the handler's term under the same answers
     and of the body under the answers of the body
     ([answers_kept_inside]). NO CONDITION ON THE TERM (the statement
     of the inlined form, [let_cont_answers_ok_inside_statement],
     takes three). From the landed [answers_kept_at_fail_any],
     [answers_kept_at_stable] and [answers_kept_at_avoid]
     (FlambdaModelExitsSpec.v).
   So two of the things that the clause of the kept form asks
   ([answers_ok] of the two terms inside) follow at the choice from
   [the_answers_ok] of the [Let_cont], which the way up is given.

   This file follows no file of the compiler. *)

From Stdlib Require Import List.
From OxCamlFlambda2 Require FlambdaModel.
From SimplifyPort Require Import Port_monad Kit_laws.
From SimplifyPortAgainstModel Require FlambdaModelExitsSpec
  SimplifyExprUpRelationSpec SimplifyLetContKeptUpClausesSpec
  SimplifyLetContKeptUpSpec.
From SimplifyPortAgainstModel Require Export SimplifyExprCorrectBaseSpec.

(* [the_answers_ok] OF A [Let_cont] THAT IS NOT RECURSIVE gives the
   premise [answers_ok_gives_kept] of the case. *)
Definition the_answers_ok_gives_kept_statement : Prop :=
  SimplifyLetContKeptUpSpec.answers_ok_gives_kept the_answers_ok.

(* [the_answers_ok] GOES INSIDE A [Let_cont] THAT IS KEPT, at every
   mask: of the handler's term under the same answers, and of the body
   under the answers of the body. *)
Definition let_cont_kept_answers_ok_inside_statement : Prop :=
  forall (k : FlambdaModel.continuation)
    (params : list FlambdaModel.variable)
    (metadata : FlambdaModel.handler_metadata)
    (handler body : FlambdaModel.expr) (mask : option (list bool))
    (after : FlambdaModelExitsSpec.answers),
    the_answers_ok
      (FlambdaModel.Let_cont_non_recursive k
         (FlambdaModel.Handler params metadata handler) body)
      after ->
    the_answers_ok handler after
    /\ the_answers_ok body
         (SimplifyLetContKeptUpClausesSpec.answers_kept_inside k
            (FlambdaModel.Handler params metadata handler) mask after).
