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

(* The proofs of SimplifyProverThroughMeetSoundSpec.v. *)

From Stdlib Require Import ZArith Bool List.
From SimplifyPort Require Import Port_monad Kit_laws.
From OxCamlFlambda2 Require Import FlambdaPrimitiveSpec.
From SimplifyPortAgainstModel Require Import SimplifyStatesSpec
  FlambdaModelIntArithKindsSpec SimplifyBinaryIntArithKindsCorrectSpec
  SimplifyProverThroughMeetSoundSpec.

Theorem through_meet_claim_monotone : through_meet_claim_monotone_statement.
Proof.
  intros St Rs X A Xm Am CX call model input_reads same covered Himp Hclaim
    x n s Hok Hheld.
  eapply wp_weaken; [ exact (Hclaim x n s Hok Hheld) | | ].
  - intros a s' Hsame xm Hreads. exact (Himp _ _ _ (Hsame xm Hreads)).
  - intros e s' H. exact H.
Qed.

Theorem numbers_agree_covers : numbers_agree_covers_statement.
Proof.
  intros cn cs cp Nk w answer_m answer Hagree.
  destruct answer as [ nums | | ]; cbn in Hagree |- *.
  - destruct Hagree as (imms & Hm & Hread).
    intros i (Hrange & Hin). rewrite Hm in Hin.
    exact (Hread i Hin Hrange).
  - exact I.
  - intros i (_ & Hin). rewrite Hagree in Hin. exact Hin.
Qed.

Theorem binary_int_arith_kind_prover_sound : binary_int_arith_kind_prover_sound_statement.
Proof.
  intros cn cs cp o Nk St Rs km Hagree.
  unfold arith_kind_prover.
  apply (through_meet_claim_monotone St Rs _ _ _ _ _ _ _ _
           (fun _ answer_m answer =>
              numbers_agree Nk (int_width km) answer_m answer)).
  - intros R answer_m answer H. exact (numbers_agree_covers _ _ _ _ _ _ _ H).
  - exact Hagree.
Qed.
