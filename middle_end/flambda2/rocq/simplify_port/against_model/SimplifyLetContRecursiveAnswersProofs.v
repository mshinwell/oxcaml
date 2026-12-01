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
   stable where the answers are (the landed
   [answers_same_among_stable], FlambdaModelExitsProofs.v), and the
   lists that a handler's term or the body binds are lists that the
   [Let_cont] binds.

   This file follows no file of the compiler. *)

From Stdlib Require Import List.
From OxCamlFlambda2 Require FlambdaModel FlambdaMapSpec
  FlambdaExitWorldSpec.
From SimplifyPort Require Import Port_monad Kit_laws.
From SimplifyPortAgainstModel Require Import SimplifyExprCorrectProofs
  SimplifyLetContRecursiveAnswersSpec.
From SimplifyPortAgainstModel Require FlambdaModelExitsSpec
  FlambdaModelExitsProofs SimplifyLetContRecursiveUpClausesSpec.

Theorem let_cont_rec_answers_ok_inside : let_cont_rec_answers_ok_inside_statement.
Proof.
  unfold let_cont_rec_answers_ok_inside_statement.
  intros hs b after [Hf Hs].
  assert
    (Hfi :
      FlambdaModelExitsSpec.answers_fail_any
        (SimplifyLetContRecursiveUpClausesSpec.rec_answers_inside hs after)).
  { intros vars w Hfail o.
    unfold SimplifyLetContRecursiveUpClausesSpec.rec_answers_inside,
      FlambdaModelExitsSpec.answers_same_among in Hfail |- *.
    destruct
      (FlambdaMapSpec.among (FlambdaExitWorldSpec.exit_cont w) (map fst hs)).
    - discriminate Hfail.
    - exact (Hf vars w Hfail o). }
  split.
  - intros k params md h Hin. split.
    + exact (Hs params (Binds_recursive_params hs b k params md h Hin)).
    + split; [exact Hfi | ].
      intros l Hl.
      unfold SimplifyLetContRecursiveUpClausesSpec.rec_answers_inside.
      apply FlambdaModelExitsProofs.answers_same_among_stable.
      exact (Hs l (Binds_recursive_handler hs b k params md h l Hin Hl)).
  - split; [exact Hfi | ].
    intros l Hl.
    unfold SimplifyLetContRecursiveUpClausesSpec.rec_answers_inside.
    apply FlambdaModelExitsProofs.answers_same_among_stable.
    exact (Hs l (Binds_recursive_body hs b l Hl)).
Qed.
