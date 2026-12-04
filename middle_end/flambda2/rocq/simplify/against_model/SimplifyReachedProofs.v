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


(* The proofs of the statements of SimplifyReachedSpec.v.

   This file follows no file of the compiler. *)

From Stdlib Require Import List.
From SimplifyPort Require Import Port_monad Kit_laws.
From SimplifyPortAgainstModel Require Import SimplifyMachineSpec
  SimplifyMachineProofs SimplifyCodesSpec SimplifyCodesDecl
  SimplifyStatesSpec SimplifyReachedSpec.

Theorem reached_stays_laws : reached_stays_laws_statement.
Proof.
  intros calls start seed. split.
  - intro s. exact (cafter_refl _ _ _ _ _ calls start seed s).
  - intros s1 s2 s3. exact (cafter_trans _ _ _ _ _ calls start seed s1 s2 s3).
Qed.

Theorem reached_call_keeps : reached_call_keeps_statement.
Proof.
  intros calls start seed c x Hc n s Hok Hx.
  pose proof (creached_call_keeps _ _ _ _ _ calls start seed c x Hc n s Hok Hx)
    as H.
  apply (proj2 (port_wp _ _ _ _ n s)).
  eapply gwp_weaken; [exact H | | ].
  - intros a s' Ha. exact Ha.
  - intros e s' [Hok' [Hg Hst]].
    split; [exact Hok' | split; [exact I | split; [exact Hg | exact Hst]]].
Qed.

Theorem simplify_seed_reached : simplify_seed_reached_statement.
Proof.
  intros calls starts st Hst. split.
  - apply cstate_start. exists st. split; [exact Hst | reflexivity].
  - apply (proj2 (held_c_parts _ _ _ _)). intros q Hq _.
    destruct q as [o v].
    apply creached_seed. exists st.
    split; [exact Hst | split; [reflexivity | exact Hq]].
Qed.

Theorem reached_grows_of_stays : reached_grows_of_stays_statement.
Proof.
  intros calls start seed s s' Hok Hst c v Hv.
  apply (proj2 (held_c_parts _ _ _ _)). intros q Hq _.
  apply (creached_later _ _ _ _ _ calls start seed (projT1 q) s s'
           (projT2 q)).
  - exact (proj1 (held_c_parts _ _ _ _) Hv q Hq Hok).
  - exact Hst.
Qed.
