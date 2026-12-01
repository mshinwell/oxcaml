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

(* THE PROOF OF THE STATEMENT OF SimplifyLetContAnswersAtUseSpec.v
   ([answers_related_at_use_gives]): the map of the handlers is the
   same, the first part is the same sentence, and what an inlinable
   entry owes in [answers_related_unchanged] is the first three parts
   of what it owes here.

   This file follows no file of the compiler: it names predicates of
   these proofs and no function of the Rocq text of Simplify. *)

From Stdlib Require Import ZArith List.
From SimplifyPort Require Import Port_monad Kit_laws.
From SimplifyPortAgainstModel Require Import
  SimplifyLetContAnswersUnchangedSpec SimplifyLetContAnswersAtUseSpec.

Theorem answers_related_at_use_gives : answers_related_at_use_gives_statement.
Proof.
  intros Rs Xs Us Ws Is Iu good s uacc tenv after [handler_of [Hrel Hin]].
  exists handler_of. split; [exact Hrel | ].
  intros k kept_params kept_kinds handler' Hk.
  destruct (Hin k kept_params kept_kinds handler' Hk)
    as [target [tenv_use [args [Hstart [Hstable [Hreb _]]]]]].
  exists target, tenv_use, args.
  split; [exact Hstart | split; [exact Hstable | exact Hreb]].
Qed.
