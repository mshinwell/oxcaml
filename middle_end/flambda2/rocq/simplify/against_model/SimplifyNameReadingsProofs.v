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


(* The proofs of SimplifyNameReadingsSpec.v.

   This file follows no file of the compiler. *)

From SimplifyPort Require Import Port_monad Kit_laws.
From SimplifyPortAgainstModel Require Import SimplifyMachineSpec
  SimplifyCodesSpec SimplifyStatesSpec SimplifyStatesProofs
  SimplifyNameReadingsSpec.

Theorem gname_reads_follow : gname_reads_follow_statement.
Proof.
  intros O El_o O1 El_o1 MC St Id D Mo t nr s s' i x Hf Hss [d [Hd Hx]].
  exists d. split; [exact (Hf s s' Hss i d Hd) | exact Hx].
Qed.

Theorem gname_new_unread : gname_new_unread_statement.
Proof.
  intros O El_o O1 El_o1 MC St Id D Mo t nr s s' i v x y Hf Hone Hss Hok
    Hnew Hi Hv Hyx.
  subst y.
  pose proof (gname_reads_follow O El_o O1 El_o1 MC St Id D Mo t nr s s' v x
                Hf Hss Hv)
    as Hv'.
  pose proof (Hone s' v i x Hok Hv' Hi) as Heq. subst v.
  destruct Hv as [d [Hd _]]. unfold gnew_at in Hnew. congruence.
Qed.

Theorem name_new_unread : name_new_unread_statement.
Proof.
  intros St Id D Mo t nr s s' i v x y Hf Hone Hss Hok Hnew Hi Hv Hyx.
  subst y.
  pose proof (reads_at_stays St Id D Mo t nr s s' v x Hf Hss Hv) as Hv'.
  pose proof (Hone s' v i x Hok Hv' Hi) as Heq. subst v.
  destruct Hv as [d [Hd _]]. unfold new_at in Hnew. congruence.
Qed.
