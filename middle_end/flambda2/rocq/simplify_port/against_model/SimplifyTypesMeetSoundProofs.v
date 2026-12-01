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

(* The proofs of SimplifyTypesMeetSoundSpec.v. *)

From Stdlib Require Import ZArith Bool List.
From SimplifyPort Require Import Port_monad.
From SimplifyPortAgainstModel Require Import SimplifyTypingEnvContractsSpec
  FlambdaPortIntArithInvalidProofs SimplifyTypesMeetSoundSpec.
From OxCamlFlambda2Types Require Import FlambdaMeetSpec FlambdaMeetProofs
  FlambdaMeetClosuresSpec FlambdaMeetClosuresProofs.

Theorem types_meet_bottom_sound : types_meet_bottom_sound_statement.
Proof.
  intros R join te ty1 ty2 tenv t1 t2 Hjoin Hasked Hagrees.
  apply (if_returns_weaken _ _ _ Hagrees).
  intros answer Hans Hbottom. subst answer.
  intros statics valuation v (Hstatics & Hsat & _).
  destruct Hasked as (Hte & _ & _ & Hwf).
  destruct (Hans tenv Hte) as [fuel Hm].
  exact (meet_answers_bottom (meet_to_prove join fuel)
           (proj1 (meet_to_prove_sound join fuel Hjoin))
           statics valuation tenv t1 t2 v Hwf Hstatics Hsat Hm).
Qed.

Theorem types_meet_sound : types_meet_sound_statement.
Proof.
  intros R join te ty1 ty2 tenv t1 t2 Hjoin Hasked Hagrees.
  apply (if_returns_weaken _ _ _ Hagrees).
  intros answer Hans ty te' tenv' t Hok Hte' Hty statics valuation v
    Hstatics Hsat Hv1 Hv2.
  subst answer.
  destruct Hasked as (Hte & _ & _ & Hwf).
  destruct (Hans tenv Hte) as [fuel Hm].
  specialize (Hm tenv' t Hte' Hty).
  destruct (proj1 (meet_to_prove_sound join fuel Hjoin) statics valuation
              tenv t1 t2 v _ Hwf Hstatics Hsat Hv1 Hv2 Hm)
    as (t0 & tenv0 & valuation' & Heq & Hext & Hsat' & Hv & _).
  injection Heq as <- <-.
  exists valuation'. split; [ exact Hext | split; assumption ].
Qed.
