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

(* The theorem here, proved in SimplifyTypesTaggedImmediatesProverSoundProofs.v,
   concludes the group of contracts [provers] (SimplifyContractsSpec.v) about
   [unboxed_prover] of Number_adjuncts.For_tagged_immediates, the compiler's
   prover of tagged immediates. README.md explains the terms reading, contract
   and model.

   The theorem assumes one premise, [prover_agrees_with_model]: where the
   compiler's prover answers a set, the model's prover
   [meet_equals_tagged_immediates] (rocq/types/provers/FlambdaProvers.v) answers
   a set too, and each number of the model's set is the value of a number of
   the compiler's set; where the compiler's prover answers [Invalid], so does
   the model's. *)

From Stdlib Require Import ZArith Bool List.
From Simplify Require Import Port_monad.
From SimplifyAgainstModel Require Import SimplifyContractsSpec.
From OxCamlFlambda2Types Require Import FlambdaTypingEnv FlambdaTypeGrammar
  FlambdaProvers.
Import ListNotations.

(* The premise of the theorem. By [prover_answers], it compares the answers
   for the compiler's typing environment and type, at each model environment
   and type that are readings of them and form a well-formed input. It asks
   nothing of a [Need_meet] answer. *)
(* CR mshinwell: this premise would imply both fields of [provers]. It is false
   of the compiler for a reading that covers either witness described in the CR
   at [prover_known] in SimplifyContractsSpec.v. *)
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

(* At every reading, [prover_agrees_with_model] gives the whole group
   [provers]. *)
Definition types_tagged_immediates_prover_sound_statement : Prop :=
  forall R : readings, prover_agrees_with_model R -> provers R.
