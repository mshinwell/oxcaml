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

(* This file states two theorems about [the_answers_ok] at a [Let_cont] that
   is not recursive and is kept, proved in SimplifyLetContKeptAnswersProofs.v.
   It follows no file of the compiler. README.md explains what the choice is.

   The answers ([answers] in FlambdaModelExitsSpec.v) say how the rebuilt
   term may end at an exit of the original term. [the_answers_ok], part of
   the choice in SimplifyExprCorrectBaseSpec.v, requires three things. At an
   exit where the answers permit failure, they permit every ending. Binding
   values to a list of variables that the term binds leaves the permitted
   endings unchanged (stability). For each continuation that the term binds,
   if the original exit is by another continuation and the answers permit a
   rebuilt exit by the bound one, they permit every ending at that original
   exit (avoidance).

   - [the_answers_ok_gives_kept_statement]: [the_answers_ok] satisfies the
     premise [answers_ok_gives_kept] of the case (SimplifyLetContKeptUpSpec.v).
   - [let_cont_kept_answers_ok_inside_statement]: if [the_answers_ok] holds
     of the [Let_cont], it holds of the handler's term and of the body, at
     every mask and with no condition on the term. *)

From Stdlib Require Import List.
From OxCamlFlambda2 Require FlambdaTermLanguage.
From Simplify Require Import Port_monad Kit_laws.
From SimplifyAgainstModel Require FlambdaModelExitsSpec
  SimplifyExprUpRelationSpec SimplifyLetContKeptUpClausesSpec
  SimplifyLetContKeptUpSpec.
From SimplifyAgainstModel Require Export SimplifyExprCorrectBaseSpec.

(* [answers_ok_gives_kept]: the answers have avoidance at the continuation
   of the [Let_cont] and stability at the parameters of its handler. *)
Definition the_answers_ok_gives_kept_statement : Prop :=
  SimplifyLetContKeptUpSpec.answers_ok_gives_kept the_answers_ok.

(* The handler keeps the original answers. The body uses [answers_kept_inside]:
   at an accepted exit by [k], these answers permit only the same exit with
   its values filtered by [mask]. *)
Definition let_cont_kept_answers_ok_inside_statement : Prop :=
  forall (k : FlambdaIdentifiers.continuation)
    (params : list FlambdaIdentifiers.variable)
    (metadata : FlambdaTermLanguage.handler_metadata)
    (handler body : FlambdaTermLanguage.expr) (mask : option (list bool))
    (after : FlambdaModelExitsSpec.answers),
    the_answers_ok
      (FlambdaTermLanguage.Let_cont_non_recursive k
         (FlambdaTermLanguage.Handler params metadata handler) body)
      after ->
    the_answers_ok handler after
    /\ the_answers_ok body
         (SimplifyLetContKeptUpClausesSpec.answers_kept_inside k
            (FlambdaTermLanguage.Handler params metadata handler) mask after).
