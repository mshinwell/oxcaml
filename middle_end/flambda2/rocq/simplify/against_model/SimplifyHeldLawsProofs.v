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


(* The proofs of the statements of SimplifyHeldLawsSpec.v.

   This file follows no file of the compiler. *)

From Stdlib Require Import List.
From SimplifyPort Require Import Port_monad Kit_laws.
From SimplifyPortAgainstModel Require Import SimplifyMachineSpec
  SimplifyCodesSpec SimplifyCodesDecl SimplifyStatesSpec SimplifyReachedSpec
  SimplifyReachedProofs SimplifyHeldLawsSpec.

Theorem held_of_returns_same : held_of_returns_same_statement.
Proof.
  intros calls start seed c x n s v Hc Hok Hx Hr.
  apply (proj2 (held_c_parts _ _ _ _)). intros q Hq _.
  apply (creached_returns _ _ _ _ _ calls start seed c x n s s v q Hc Hok).
  - intros q' Hq'. exact (proj1 (held_c_parts _ _ _ _) Hx q' Hq' Hok).
  - change (port_result (run (call_run c x) n s) = GReturned v s).
    rewrite Hr. reflexivity.
  - exact Hq.
Qed.

Theorem held_of_ret_call : held_of_ret_call_statement.
Proof.
  intros calls start seed ca cb f x s Hc Hok Hx.
  exact (held_of_returns_same calls start seed
           (mk_call_at ca cb (fun p => ret (f p))) x 0 s (f x) Hc Hok Hx
           (run_ret (f x) 0 s)).
Qed.

Theorem held_of_inverse : held_of_inverse_statement.
Proof.
  intros calls start seed ca cb g r v s Hc Hok Hr Hg.
  pose proof (held_of_ret_call calls start seed ca (c_option cb) g r s Hc Hok
                Hr) as H.
  unfold held, gheld in H |- *. cbn in H |- *. rewrite Hg in H. exact H.
Qed.

Theorem held_of_constant : held_of_constant_statement.
Proof.
  intros calls start seed cb k s Hc Hok.
  exact (held_of_ret_call calls start seed c_unit cb (fun _ => k) tt s Hc
           Hok I).
Qed.

Theorem held_in_list : held_in_list_statement.
Proof.
  intros St ca s l a H Hin.
  exact (proj1 (all_in _ l) H a Hin).
Qed.

Theorem held_parts_by_call : held_parts_by_call_statement.
Proof.
  intros calls start seed ca cb m R x b s Hc Hok Hx [n Hr] Hin.
  apply (held_in_list (reached_states calls start seed) cb s (R s x) b);
    [ | exact Hin].
  exact (held_of_returns_same calls start seed (mk_call_at ca (c_list cb) m)
           x n s (R s x) Hc Hok Hx Hr).
Qed.
