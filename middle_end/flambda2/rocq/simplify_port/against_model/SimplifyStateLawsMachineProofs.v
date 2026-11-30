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


(* The proof of SimplifyStateLawsMachineSpec.v: field by field, the
   claim of the alias by [port_wp], the contents by the
   run of the machine of Simplify's Rocq text.

   This file follows no file of the compiler. *)

From SimplifyPort Require Import Port_monad Kit_laws.
From SimplifyPortAgainstModel Require Import FlambdaPortIntArithInvalidSpec
  SimplifyReadingsSpec SimplifyMachineSpec SimplifyMachineProofs
  SimplifyCodesSpec SimplifyCodesDecl SimplifyStatesSpec
  SimplifyStatesProofs SimplifyMachineReadingsSpec SimplifyStateLawsSpec
  SimplifyStateLawsMachineSpec.

Lemma port_returned_iff {A : Type} (m : M A) (n : nat) (s : ocaml_state)
    (v : A) :
  run m n s = Returned v s <-> port_result (run m n s) = GReturned v s.
Proof.
  split; intro H.
  - rewrite H. reflexivity.
  - destruct (run m n s); cbn in H; try discriminate.
    injection H as -> ->. reflexivity.
Qed.

Theorem state_laws_iff : state_laws_iff_statement.
Proof.
  intros St Rs tc cr N tn nr. unfold port_state_laws. split.
  - intros [[F1 F2 F3 F4 F5] F6 F7 [F8 F9] F10 F11 F12 F13 F14 F15].
    constructor; try assumption.
    + intros s nums Hok Hh. destruct (F12 s nums Hok Hh) as [n Hn].
      exists n. exact (proj1 (port_returned_iff _ _ _ _) Hn).
    + intros s ps Hok Hh. destruct (F13 s ps Hok Hh) as [n Hn].
      exists n. exact (proj1 (port_returned_iff _ _ _ _) Hn).
    + intros k v n s Hok Hx. apply (proj1 (port_wp _ _ _ _ n s)).
      exact (F15 k v n s Hok Hx).
  - intros [F1 F2 F3 F4 F5 F6 F7 F8 F9 F10 F11 F12 F13 F14 F15].
    constructor; try assumption.
    + constructor; assumption.
    + constructor; assumption.
    + intros s nums Hok Hh. destruct (F12 s nums Hok Hh) as [n Hn].
      exists n. exact (proj2 (port_returned_iff _ _ _ _) Hn).
    + intros s ps Hok Hh. destruct (F13 s ps Hok Hh) as [n Hn].
      exists n. exact (proj2 (port_returned_iff _ _ _ _) Hn).
    + intros k v n s Hok Hx. apply (proj2 (port_wp _ _ _ _ n s)).
      exact (F15 k v n s Hok Hx).
Qed.

Theorem gstate_laws_readings_follow : gstate_laws_readings_follow_statement.
Proof.
  intros O El_o O1 El_o1 MC dacc_c te_c ty_c smp_c bvar_c num_c nset_c
    pset_c k_c St CD VD Rs Ns tc cr tn nr alias_of elements pair_elements
    [F1 F2 F3 F4 F5].
  constructor; assumption.
Qed.

Theorem greadings_follow_type_env : greadings_follow_type_env_statement.
Proof.
  intros O El_o O1 El_o1 MC dacc_c te_c ty_c smp_c bvar_c St Rs
    [F1 F2 F3 F4 F5].
  constructor; assumption.
Qed.

Theorem readings_follow_iff : readings_follow_iff_statement.
Proof.
  intros St Rs. unfold port_readings_follow. split.
  - intros [F1 F2 F3 F4 F5]. constructor; assumption.
  - intros [F1 F2 F3 F4 F5]. constructor; assumption.
Qed.

Theorem type_env_follow_iff : type_env_follow_iff_statement.
Proof.
  intros St Rs. unfold port_type_env_follow. split.
  - intros [F1 F2]. constructor; assumption.
  - intros [F1 F2]. constructor; assumption.
Qed.
