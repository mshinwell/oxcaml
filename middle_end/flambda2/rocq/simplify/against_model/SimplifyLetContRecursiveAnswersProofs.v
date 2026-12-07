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

(* The proof of the statement of
   SimplifyLetContRecursiveAnswersSpec.v: the answers inside permit
   every ending where the run fails, because the answers do and an
   exit by a continuation of the group is no failure; they are
   stable where the answers are and avoid what the answers avoid (the
   [answers_same_among_stable] and [answers_same_among_avoid],
   FlambdaModelExitsProofs.v), and the lists and the continuations
   that a handler's term or the body binds are bound by the
   [Let_cont]; a continuation that the group has a handler for is
   bound by it (the [lookup_in], FlambdaContainerTypesProofs.v).

   This file follows no file of the compiler. *)

From Stdlib Require Import List.
From OxCamlFlambda2 Require FlambdaTermLanguage FlambdaContainerTypesSpec FlambdaContainerTypesProofs
  FlambdaExitWorldSpec.
From Simplify Require Import Port_monad Kit_laws.
From SimplifyAgainstModel Require Import SimplifyExprCorrectProofs
  SimplifyLetContRecursiveAnswersSpec.
From SimplifyAgainstModel Require FlambdaModelExitsSpec
  FlambdaModelExitsProofs SimplifyLetContRecursiveUpClausesSpec.

Theorem let_cont_rec_answers_ok_inside : let_cont_rec_answers_ok_inside_statement.
Proof.
  unfold let_cont_rec_answers_ok_inside_statement.
  intros hs b after [Hf [Hs Ha]].
  assert
    (Hfi :
      FlambdaModelExitsSpec.answers_fail_any
        (SimplifyLetContRecursiveUpClausesSpec.rec_answers_inside hs after)).
  { intros vars w Hfail o.
    unfold SimplifyLetContRecursiveUpClausesSpec.rec_answers_inside,
      FlambdaModelExitsSpec.answers_same_among in Hfail |- *.
    destruct
      (FlambdaContainerTypesSpec.among (FlambdaExitWorldSpec.exit_cont w) (map fst hs)).
    - discriminate Hfail.
    - exact (Hf vars w Hfail o). }
  split; [ | split].
  - intros k Hk.
    destruct (FlambdaContainerTypesSpec.lookup k hs) as [h | ] eqn:E;
      [ | exact (False_ind _ (Hk eq_refl))].
    exact (Ha k
             (Binds_cont_recursive hs b k h
                (FlambdaContainerTypesProofs.lookup_in k h hs E))).
  - intros k params md h Hin. split.
    + exact (Hs params (Binds_recursive_params hs b k params md h Hin)).
    + split; [exact Hfi | split].
      * intros l Hl.
        unfold SimplifyLetContRecursiveUpClausesSpec.rec_answers_inside.
        apply FlambdaModelExitsProofs.answers_same_among_stable.
        exact (Hs l (Binds_recursive_handler hs b k params md h l Hin Hl)).
      * intros k' Hk'.
        unfold SimplifyLetContRecursiveUpClausesSpec.rec_answers_inside.
        apply FlambdaModelExitsProofs.answers_same_among_avoid.
        exact (Ha k'
                 (Binds_cont_recursive_handler hs b k params md h k' Hin
                    Hk')).
  - split; [exact Hfi | split].
    + intros l Hl.
      unfold SimplifyLetContRecursiveUpClausesSpec.rec_answers_inside.
      apply FlambdaModelExitsProofs.answers_same_among_stable.
      exact (Hs l (Binds_recursive_body hs b l Hl)).
    + intros k' Hk'.
      unfold SimplifyLetContRecursiveUpClausesSpec.rec_answers_inside.
      apply FlambdaModelExitsProofs.answers_same_among_avoid.
      exact (Ha k' (Binds_cont_recursive_body hs b k' Hk')).
Qed.
