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

(* The proofs of SimplifyTypesTaggedImmediatesProverSoundSpec.v. *)

From Stdlib Require Import ZArith Bool List.
From SimplifyPort Require Import Port_monad.
From SimplifyPortAgainstModel Require Import SimplifyContractsSpec
  FlambdaPortIntArithInvalidProofs
  SimplifyTypesTaggedImmediatesProverSoundSpec.
From OxCamlFlambda2Types Require Import FlambdaSimplifyArithSpec.

Theorem types_tagged_immediates_prover_sound : types_tagged_immediates_prover_sound_statement.
Proof.
  intros R Hagrees. split.
  - intros te ty tenv ty_m Hte Hty Hwf.
    apply (if_returns_weaken _ _ _ (Hagrees te ty tenv ty_m Hte Hty Hwf)).
    intros answer Hans nums Hknown i Hpossible. subst answer.
    destruct Hans as (imms & Hmodel & Hcovered).
    unfold possible_tagged_immediate in Hpossible.
    rewrite Hmodel in Hpossible.
    exact (Hcovered i (proj2 Hpossible)).
  - intros te ty tenv ty_m Hte Hty Hwf.
    apply (if_returns_weaken _ _ _ (Hagrees te ty tenv ty_m Hte Hty Hwf)).
    intros answer Hans Hinvalid i Hpossible. subst answer.
    unfold possible_tagged_immediate in Hpossible.
    rewrite Hans in Hpossible.
    exact (proj2 Hpossible).
Qed.
