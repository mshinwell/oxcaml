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


(* THE ANSWERS OF A [Let_cont] WITH EXTRA PARAMETERS, WHERE NONE STAYS,
   ARE THOSE OF THE [Let_cont] KEPT. [answers_masked_at] of the model's
   way up (FlambdaModelLetContExtraMaskedSpec.v) with
   the mask of the extra parameters keeping none of none
   ([Some []]), places that are all those of kept parameters and at
   least as many as the values kept, and a [passes] that permits some
   values at each exit by [k] that the handler accepts, says at every
   variables, exit and ending what [answers_kept_at]
   (FlambdaModelExitsSpec.v) says. Where [passes] permits none at an
   exit, [answers_masked_at] permits no ending there and
   [answers_kept_at] permits one: the third premise is needed.

   A statement of the model's definitions only, for the way up of a
   [Let_cont] whose rewrite adds no extra argument. The proof is in
   FlambdaModelMaskedKeptProofs.v. No file of the compiler was read
   for this file; it names no function of Simplify. *)

From Stdlib Require Import ZArith List.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaValueSpec
  FlambdaSemanticsSpec FlambdaExitWorldSpec FlambdaUnusedParamsSpec.
From SimplifyPortAgainstModel Require Import FlambdaModelExitsSpec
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
