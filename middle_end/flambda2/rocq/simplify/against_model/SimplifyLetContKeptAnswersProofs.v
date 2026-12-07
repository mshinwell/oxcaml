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

(* The proofs of the two statements of
   SimplifyLetContKeptAnswersSpec.v: the first from the constructors
   of [binds_cont] and [binds_list] at the [Let_cont]; the second
   from those of the terms inside and the three theorems of
   [answers_kept_at] (FlambdaModelExitsProofs.v).

   This file follows no file of the compiler. *)

From Stdlib Require Import List.
From OxCamlFlambda2 Require FlambdaTermLanguage.
From Simplify Require Import Port_monad Kit_laws.
From SimplifyAgainstModel Require Import SimplifyLetContKeptAnswersSpec.
From SimplifyAgainstModel Require FlambdaModelExitsSpec
  FlambdaModelExitsProofs SimplifyExprUpRelationSpec
  SimplifyLetContKeptUpClausesSpec SimplifyLetContKeptUpSpec.

Theorem the_answers_ok_gives_kept : the_answers_ok_gives_kept_statement.
Proof.
  unfold the_answers_ok_gives_kept_statement,
    SimplifyLetContKeptUpSpec.answers_ok_gives_kept.
  intros k h body after [_ [Hs Ha]].
  destruct h as [params metadata handler].
  split.
  - exact (Ha k
             (Binds_cont_non_recursive k
                (FlambdaTermLanguage.Handler params metadata handler) body)).
  - exact (Hs params (Binds_handler_params k params metadata handler body)).
Qed.

Theorem let_cont_kept_answers_ok_inside : let_cont_kept_answers_ok_inside_statement.
Proof.
  unfold let_cont_kept_answers_ok_inside_statement.
  intros k params metadata handler body mask after [Hf [Hs Ha]].
  unfold SimplifyLetContKeptUpClausesSpec.answers_kept_inside.
  split.
  - split; [exact Hf | split].
    + intros l Hl.
      exact (Hs l (Binds_handler k params metadata handler body l Hl)).
    + intros k1 Hk1.
      exact (Ha k1
               (Binds_cont_handler k params metadata handler body k1 Hk1)).
  - split; [ | split].
    + exact (FlambdaModelExitsProofs.answers_kept_at_fail_any k _ mask after
               Hf).
    + intros l Hl.
      apply FlambdaModelExitsProofs.answers_kept_at_stable.
      exact (Hs l
               (Binds_let_cont_body k
                  (FlambdaTermLanguage.Handler params metadata handler) body l Hl)).
    + intros k1 Hk1.
      apply FlambdaModelExitsProofs.answers_kept_at_avoid.
      exact (Ha k1
               (Binds_cont_let_cont_body k
                  (FlambdaTermLanguage.Handler params metadata handler) body k1 Hk1)).
Qed.
