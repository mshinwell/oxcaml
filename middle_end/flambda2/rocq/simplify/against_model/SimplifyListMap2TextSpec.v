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


(* CR mshinwell: list_map2_text transcribes stdlib/list.ml (136-146,
   the function map2 of List; Git blob
   f99dc3f8e3b8374c6376efb1ca2031565b1d1a06), a file under the
   compiler's licence (LGPL-2.1 with the special exception on linking,
   the file LICENSE at the root of this repository). THOSE ELEVEN
   LINES ARE TRANSCRIBED, AND NOTHING ELSE OF THAT FILE. The remainder
   is written for these proofs: the claim and the comments. The head
   above is the MIT head of this folder. For this mixed file, which
   notice should it carry: the donor's head, this one, or both with
   separately scoped notices? *)

(* This file gives the text of the function [map2] of the standard library,
   and the claim [listlabels_map2_text_claim] that the declared
   [ListLabels.map2] runs as that text: with each function, pair of lists,
   fuel and state, the two runs have the same end, value and state. The
   claim is not proved; a statement that takes it has it as a premise. It
   has the form of [fold_left_map2_text_claim]
   (SimplifyFoldLeftMap2TextSpec.v). The claim takes [ListLabels.map2] to be
   [map2] of stdlib/list.ml, since stdlib/listLabels.ml includes List.
   README.md explains the terms declared function, claim of text, walk, the
   form of the states and Rocq text of Simplify.

   The field [listlabels_map2] of the group [inline_terms]
   (SimplifyExprInlineContractsSpec.v) says that each element of the answer
   is an answer of the function given, but it names no state of a run. With
   [listlabels_map2_text_claim], a walk in the form of the states goes
   through the runs of the function given, in their order.
   [ListLabels.map2] is called by the text of
   [inline_linearly_used_continuation] (Simplify_apply_cont_expr.v 71 to 95;
   simplify/simplify_apply_cont_expr.ml 42 to 62), on the parameters of an
   inlined handler and the arguments of the use. Two statements in
   SimplifyApplyContInlineAtCallsSpec.v and one in
   SimplifyApplyContUpAtCallsSpec.v take the claim as a premise. *)

From Stdlib Require Import List.
Require Stdlib.Strings.String.
From Simplify Require Import Port_monad.
From Simplify.decl Require ListLabels Stdlib_.
Import ListNotations.

(* ======================================================================== *)
(* 1. The text                                                              *)
(* ======================================================================== *)

(* This is the text of [map2] (stdlib/list.ml 136 to 146) in the monad. It
   takes two pairs at a time: at a list of one element and a list of two or
   more, it calls the declared [invalid_arg] without running [f]. *)
Fixpoint list_map2_text {A B C : Type} (f : A -> B -> M C) (l1 : list A)
    (l2 : list B) {struct l1} : M (list C) :=
  match l1, l2 with
  | [], [] => ret []
  | [a1], [b1] =>
    let* r1 := f a1 b1 in
    ret [r1]
  | a1 :: a2 :: l1, b1 :: b2 :: l2 =>
    let* r1 := f a1 b1 in
    let* r2 := f a2 b2 in
    let! tmp1 := list_map2_text f l1 l2 in
    ret (r1 :: r2 :: tmp1)
  | _, _ => Simplify.decl.Stdlib_.invalid_arg "List.map2"%string
  end.

(* ======================================================================== *)
(* 2. The claim                                                             *)
(* ======================================================================== *)

(* [ListLabels.map2] runs as [list_map2_text]. The claim takes tail_mod_cons
   on [map2] to change only how the answered list is built, not the order of
   the calls of [f] nor what is answered or raised. *)
Definition listlabels_map2_text_claim : Prop :=
  forall (A B C : Type) (f : A -> B -> M C) (l1 : list A) (l2 : list B)
    (n : nat) (st : ocaml_state),
    run (Simplify.decl.ListLabels.map2 f l1 l2) n st
    = run (list_map2_text f l1 l2) n st.
