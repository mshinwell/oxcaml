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


(* [masked_at_no_extra_kept_at_statement] is about the model only, for the
   way up of a [Let_cont] whose rewrite adds no extra argument; the proof
   is in FlambdaModelMaskedKeptProofs.v. It relates [answers_masked_at]
   (FlambdaModelLetContExtraMaskedSpec.v) to [answers_kept_at]
   (FlambdaModelExitsSpec.v), which say which endings are permitted at an
   exit by [k] and use [after] at the other exits. README.md explains the
   terms model and way up.

   With the extra mask [Some []], which keeps no extra parameter, the two
   permit the same endings at every valuation and exit. The theorem
   assumes that every place is that of a kept parameter, that there are
   at least as many places as values kept, and that, if the exit is by [k]
   and the handler accepts it, [passes] permits a list of extra values,
   which may be empty. *)

From Stdlib Require Import ZArith List.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaValueSpec
  FlambdaSemanticsSpec FlambdaExitWorldSpec FlambdaUnusedParamsSpec.
From SimplifyAgainstModel Require Import FlambdaModelExitsSpec
  FlambdaModelLetContExtraSpec FlambdaModelLetContExtraMaskedSpec.
Import ListNotations.

Definition masked_at_no_extra_kept_at_statement : Prop :=
  forall (k : continuation) (metadata : handler_metadata)
    (mask : option (list bool)) (places : list bool)
    (passes : env -> exit_world -> list value -> Prop) (after : answers)
    (vars : env) (w : exit_world) (o : ending),
    (forall b : bool, In b places -> b = true) ->
    length (keep_all_or mask (exit_values w)) <= length places ->
    (exit_cont w = k -> accepts metadata w ->
     exists extras : list value, passes vars w extras) ->
    answers_masked_at k metadata mask places (Some []) passes after vars w o
    <-> answers_kept_at k metadata mask after vars w o.
