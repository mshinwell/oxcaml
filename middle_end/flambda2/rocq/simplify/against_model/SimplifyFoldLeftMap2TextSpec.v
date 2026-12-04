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


(* CR mshinwell: [fold_left_map2_aux_text] and [fold_left_map2_text]
   transcribe the function [fold_left_map2] of Misc.Stdlib.List, lines 272 to
   281 of utils/misc.ml (Git blob 27ccd231f2cb331577a549cb4fc83c825fb9ef87).
   That file is under the compiler's licence: LGPL-2.1 with the special
   exception on linking (the file LICENSE at the root of this repository).
   The claim and the comments are written for these proofs, and the header
   above is the MIT header of this folder. Which notice should this mixed file
   carry: the header of utils/misc.ml, this one, or both, each with its own
   scope? *)

(* This file states a contract of text for the declared function
   [Misc.Stdlib.List.fold_left_map2] of utils/misc.ml: the claim that it runs
   as a Rocq text given here, at every input, fuel and state. README.md
   explains the terms contract, declared function, reading and Rocq text of
   Simplify. The file has no theorem.

   [fold_left_map2_aux_text] and [fold_left_map2_text] are the text: they
   transcribe lines 272 to 281 of utils/misc.ml in the monad of the Rocq text
   of Simplify. Apart from these ten lines the file follows no file of the
   compiler.

   [fold_left_map2_text_claim] is the claim. It is about the run alone and
   names no reading. It is a definition, not a field of a group of contracts,
   and it is not proved: a theorem that assumes it takes it as a premise.

   The field [fold_left_map2_inv] of [library] (SimplifyExprContractsSpec.v)
   takes an invariant that does not depend on the state. With this claim a
   proof can follow the state through the fold instead, by induction on the
   two lists. [fold_meets_states_statement] and [fold_meets_keeps_statement]
   (SimplifyFoldMeetsStatesSpec.v) assume it for the fold in
   [add_continuation_use], env/Continuation_uses_env.v, which follows
   env/continuation_uses_env.ml lines 80 to 90. The function given to that
   fold calls [T.unknown_with_subkind] and, if it returns, [T.meet]. *)

From Stdlib Require Import List.
Require Stdlib.Strings.String.
From Simplify Require Import Port_monad.
From Simplify.decl Require List Misc Stdlib_.
Import ListNotations.

(* ======================================================================== *)
(* 1. The text                                                              *)
(* ======================================================================== *)

(* The inner function of [fold_left_map2] (utils/misc.ml lines 273 to 279),
   in the monad. [res] holds the results so far, the newest first. *)
Fixpoint fold_left_map2_aux_text {Acc A B R : Type}
    (f : Acc -> A -> B -> M (Acc * R)) (accu : Acc) (res : list R)
    (l1 : list A) (l2 : list B) {struct l1} : M (Acc * list R) :=
  match l1, l2 with
  | [], [] =>
    let! tmp1 := Simplify.decl.List.rev res in
    ret (accu, tmp1)
  | a1 :: l1, a2 :: l2 =>
    let* '(accu', r) := f accu a1 a2 in
    fold_left_map2_aux_text f accu' (r :: res) l1 l2
  | _, _ => Simplify.decl.Stdlib_.invalid_arg "fold_left_map2"%string
  end.

(* The text of [fold_left_map2] (utils/misc.ml lines 272 and 281): the inner
   function, started with no results. *)
Definition fold_left_map2_text {Acc A B R : Type}
    (f : Acc -> A -> B -> M (Acc * R)) (accu : Acc) (l1 : list A)
    (l2 : list B) : M (Acc * list R) :=
  fold_left_map2_aux_text f accu [] l1 l2.

(* ======================================================================== *)
(* 2. The claim                                                             *)
(* ======================================================================== *)

(* The claim: the declared [Misc.Stdlib.List.fold_left_map2] runs as its
   text. Evidence: utils/misc.ml lines 272 to 281. *)
Definition fold_left_map2_text_claim : Prop :=
  forall (Acc A B R : Type) (f : Acc -> A -> B -> M (Acc * R)) (accu : Acc)
    (l1 : list A) (l2 : list B) (n : nat) (st : ocaml_state),
    run (Simplify.decl.Misc.Stdlib.List.fold_left_map2 f accu l1 l2) n st
    = run (fold_left_map2_text f accu l1 l2) n st.
