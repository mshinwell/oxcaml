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

(* The proofs of SimplifyTypesAddEquationSoundSpec.v. *)

From Stdlib Require Import ZArith Bool List.
From SimplifyPort Require Import Port_monad.
From SimplifyPortAgainstModel Require Import SimplifyTypingEnvContractsSpec
  FlambdaPortIntArithInvalidProofs SimplifyTypesAddEquationPreservesSpec
  SimplifyTypesAddEquationSoundSpec.
From OxCamlFlambda2Types Require Import FlambdaMeetSpec
  FlambdaMeetClosuresSpec FlambdaMeetClosuresProofs.

Theorem types_add_equation_sound : types_add_equation_sound_statement.
Proof.
  intros R name_of join te nm ty tenv n t Hjoin Hasked Hagrees.
  apply (if_returns_weaken _ _ _ Hagrees).
  intros te' Hans tenv' Hte' statics valuation v Hstatics Hsat Hn Hv.
  destruct Hasked as (Hte & _ & _ & Hfits & Ht).
  destruct (Hans tenv tenv' Hte Hte') as [fuel Hadd].
  destruct (proj1 (typing_env_functions_of_meet_to_prove join fuel Hjoin)
              statics valuation tenv tenv' n t v Hfits Ht Hstatics Hsat Hn
              Hv Hadd)
    as (valuation' & Hext & Hsat' & _).
  exists valuation'. split; assumption.
Qed.
