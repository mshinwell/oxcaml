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

(* THE PROVER OF THE TAGGED IMMEDIATES, OF A PROVER THAT ANSWERS AS THE
   MODEL'S.

   The group [provers] (SimplifyContractsSpec.v) asks of the compiler's
   [unboxed_prover] of the tagged immediates that the model's prover
   knows at least what it knows. Here the group is shown, word for
   word, from one premise that stays assumed: THE COMPILER'S PROVER IS
   COVERED BY THE MODEL'S ([prover_agrees_with_model]), in the shape of
   the claims of a prover through the meet of the unary units: where
   it answers a set, the model's [meet_equals_tagged_immediates]
   (rocq/types/provers/FlambdaProvers.v) answers a set too, each of
   whose numbers is read from a number of the compiler's set; where it
   answers [Invalid], so does the model's; of [Need_meet] nothing is
   asked. This is what the tests compare (the comments of the fields
   of [provers]). Nothing of the model is needed beyond the definition
   of [possible_tagged_immediate]
   (rocq/deprecated/simplify/FlambdaSimplifyArithSpec.v). *)

From Stdlib Require Import ZArith Bool List.
From SimplifyPort Require Import Port_monad.
From SimplifyPortAgainstModel Require Import SimplifyContractsSpec.
From OxCamlFlambda2Types Require Import FlambdaTypingEnv FlambdaTypeGrammar
  FlambdaProvers.
Import ListNotations.

(* THE PREMISE THAT STAYS ASSUMED. *)
Definition prover_agrees_with_model (R : readings) : Prop :=
  prover_answers R
    (fun tenv ty_m answer =>
       match answer with
       | T.Known_result nums =>
         exists imms : list Z,
           Provers.meet_equals_tagged_immediates tenv ty_m
           = Some (Meet_shortcut.Known_result imms)
           /\ forall i : Z,
                In i imms ->
                exists c : Num.t,
                  In c (contents_of R nums) /\ value_of R c = i
       | T.Invalid =>
         Provers.meet_equals_tagged_immediates tenv ty_m
         = Some Meet_shortcut.Invalid
       | T.Need_meet => True
       end).

(* The group [provers], word for word. *)
Definition types_tagged_immediates_prover_sound_statement : Prop :=
  forall R : readings, prover_agrees_with_model R -> provers R.
