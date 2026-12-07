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

(* The statement here is about the model alone. It passes the condition
   [the_answers_ok] on answers, used at the choice, from a recursive
   [Let_cont] to its handlers and its body, and gives four of the conditions
   that the clause of [asks_up] for a recursive [Let_cont] asks. It is proved
   in SimplifyLetContRecursiveAnswersProofs.v; [the_answers_ok] is defined in
   SimplifyExprCorrectBaseSpec.v and the clause in
   SimplifyLetContRecursiveUpClausesSpec.v. README.md explains the terms
   model and the choice.

   Answers ([answers], FlambdaModelExitsSpec.v) say what the rebuilt term
   may do where the term leaves. Suppose [the_answers_ok] holds of a
   recursive [Let_cont] under [after]. For each continuation [k] of the
   group, where the term exits by another continuation, [after] allows a
   rebuilt exit by [k] only if it allows every ending for that exit
   ([answers_avoid]). Binding values to the parameters of a handler leaves
   the allowed endings unchanged ([answers_stable]). And [the_answers_ok]
   holds of each handler and of the body under [rec_answers_inside]: these
   answers agree with [after] except at exits by a continuation of the
   group, where the rebuilt term leaves as the term does.

   This file follows no file of the compiler. *)

From Stdlib Require Import List.
From OxCamlFlambda2 Require FlambdaTermLanguage FlambdaContainerTypesSpec.
From Simplify Require Import Port_monad Kit_laws.
From SimplifyAgainstModel Require FlambdaModelExitsSpec
  SimplifyLetContRecursiveUpClausesSpec.
From SimplifyAgainstModel Require Export SimplifyExprCorrectSpec.

(* [hs] is the group of handlers and [b] the body of the [Let_cont]. *)
Definition let_cont_rec_answers_ok_inside_statement : Prop :=
  forall
    (hs : list (FlambdaIdentifiers.continuation * FlambdaTermLanguage.continuation_handler))
    (b : FlambdaTermLanguage.expr) (after : FlambdaModelExitsSpec.answers),
    the_answers_ok (FlambdaTermLanguage.Let_cont_recursive hs b) after ->
    (forall k : FlambdaIdentifiers.continuation,
       FlambdaContainerTypesSpec.lookup k hs <> None ->
       FlambdaModelExitsSpec.answers_avoid k after)
    /\ (forall (k : FlambdaIdentifiers.continuation)
       (params : list FlambdaIdentifiers.variable)
       (md : FlambdaTermLanguage.handler_metadata) (h : FlambdaTermLanguage.expr),
       In (k, FlambdaTermLanguage.Handler params md h) hs ->
       FlambdaModelExitsSpec.answers_stable params after
       /\ the_answers_ok h
            (SimplifyLetContRecursiveUpClausesSpec.rec_answers_inside hs
               after))
    /\ the_answers_ok b
         (SimplifyLetContRecursiveUpClausesSpec.rec_answers_inside hs after).
