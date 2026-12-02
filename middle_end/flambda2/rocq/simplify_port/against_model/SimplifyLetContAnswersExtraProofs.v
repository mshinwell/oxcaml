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

(* THE PROOFS OF THE TWO STATEMENTS OF
   SimplifyLetContAnswersExtraSpec.v: the relation
   [answers_related_extra] gives [answers_related_at_use]
   ([answers_related_extra_gives]) and gives [extra_answers_related]
   at the readings of the state
   ([answers_related_extra_gives_extra]). Each is one conjunct of the
   definition.

   This file follows no file of the compiler. *)

From Stdlib Require Import ZArith List.
From SimplifyPort Require Import Port_monad Kit_laws.
From SimplifyPortAgainstModel Require Import
  SimplifyLetContAnswersAtUseSpec SimplifyExprExtraUseReadingsSpec
  SimplifyLetContAnswersExtraSpec.

Theorem answers_related_extra_gives : answers_related_extra_gives_statement.
Proof.
  intros Rs Xs Us Ws Is Iu Ps good s uacc tenv after [Hat _]. exact Hat.
Qed.

Theorem answers_related_extra_gives_extra : answers_related_extra_gives_extra_statement.
Proof.
  intros Rs Xs Us Ws Is Iu Ps good s uacc tenv after [_ Hextra]. exact Hextra.
Qed.
