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

(* THE ARMS OF A [Let] ARE MONOTONE in the predicate of the recursion:
   [let_reads_arm_mono], [let_asks_arm_mono] (and [later_ok_mono], which
   they use), the lemmas of SimplifyExprCorrectProofs.v, the same
   statements (in SimplifyLetArmsMonoSpec.v) and proofs, in a file of
   their own, so that the record of SimplifyExprGeneralChoiceSpec.v can
   give them at its arms of today (SimplifyExprCorrectProofs.v requires
   that file).

   This file follows no file of the compiler. *)

From SimplifyPort Require Import Port_monad Kit_laws.
From SimplifyPortAgainstModel Require Import SimplifyCodesSpec
  SimplifyCodesDecl SimplifyExprCorrectSpec SimplifyLetArmsMonoSpec.
From SimplifyPortAgainstModel Require SimplifyLetClausesSpec.

(* A call asked after a state gives more of a larger property. *)
Theorem later_ok_mono : later_ok_mono_statement.
Proof.
  intros St s0 cx A x m Q Q' H Hl n s Hok Hst Hh.
  apply (wp_weaken m (Q s) (Q' s) any_exn any_exn n s
           (Hl n s Hok Hst Hh)); auto.
Qed.

Theorem let_reads_arm_mono : let_reads_arm_mono_statement.
Proof.
  intros St Rs A A' H s expr x kind d b.
  unfold SimplifyLetClausesSpec.let_reads_arm, descr_then.
  apply later_ok_mono. intros s0 dsc s1 [le [Hle Hopen]].
  exists le. split; [exact Hle |]. revert Hopen.
  apply later_ok_mono. intros s2 opened s3 (xb & x' & b' & H1 & H2 & H3).
  exists xb, x', b'. split; [exact H1 |]. split; [exact H2 |].
  intros s4 Hok4 Hst4. destruct (H3 s4 Hok4 Hst4) as [H4 H5].
  split; [exact H4 | exact (H _ _ _ H5)].
Qed.

Theorem let_asks_arm_mono : let_asks_arm_mono_statement.
Proof.
  intros St Rs Xs good A A' H s dacc tenv md expr x kind d b.
  unfold SimplifyLetClausesSpec.let_asks_arm, descr_then.
  apply later_ok_mono. intros s0 dsc s1 Hc le Hle.
  specialize (Hc le Hle). revert Hc.
  apply later_ok_mono. intros s2 opened s3 Hc xb x' b' H1 H2.
  specialize (Hc xb x' b' H1 H2). revert Hc.
  apply later_ok_mono. intros s4 cleared s5.
  apply later_ok_mono. intros s6 named s7 Hc f.
  specialize (Hc f). revert Hc.
  apply later_ok_mono. intros s8 answer s9 [Hf Hm].
  split; [exact Hf |].
  destruct answer as [p | g]; [| exact Hm].
  destruct p as [oi z]. destruct oi as [r |]; [| exact Hm].
  revert Hm. unfold SimplifyLetClausesSpec.let_after_result.
  apply later_ok_mono. intros s10 dacc1 s11.
  apply later_ok_mono. intros s12 dacc2 s13 Hc g.
  specialize (Hc g). revert Hc.
  apply later_ok_mono. intros s14 dacc3 s15 (tenv' & K1 & K2 & K3 & K4).
  exists tenv'. split; [exact K1 |]. split; [exact K2 |].
  split; [exact K3 |].
  intros s16 Hok16 Hst16. destruct (K4 s16 Hok16 Hst16) as (A1 & A2 & A3).
  split; [exact A1 |]. split; [exact A2 | exact (H _ _ _ _ _ _ A3)].
Qed.
