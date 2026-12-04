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

(* Proofs about the types of FlambdaStateSpec.v. The induction on a
   continuation was moved here, unchanged, from the prototype of the heap
   (deprecated/heap-prototype/FlambdaHeapMachineProofs.v). No review
   needed. *)

From Stdlib Require Import List.
From OxCamlStdlib Require Import OxCamlLogic.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaValueSpec
  FlambdaStateSpec.
Import ListNotations.

(* Induction on a continuation, through the continuations it holds. *)
Lemma cont_value_induction (P : cont_value -> Prop) :
  (∀ (handler : continuation_handler) (vars : env)
     (conts : list (continuation * cont_value))
     (recursive : list (continuation * continuation_handler)),
    Forall (fun b => P (snd b)) conts ->
    P (Closure handler vars conts recursive)) ->
  (∀ k : continuation, P (Outer k)) ->
  (∀ (c : cont_value) (extra : list value), P c -> P (Extra_args c extra)) ->
  (∀ (remaining : list value) (remaining_arity return_arity : arity)
     (return_to exn_to : cont_value),
    P return_to ->
    P exn_to ->
    P (Over_application remaining remaining_arity return_arity return_to
         exn_to)) ->
  (∀ (kinds : list flambda_kind) (return_to : cont_value),
    P return_to -> P (Return_at kinds return_to)) ->
  ∀ c : cont_value, P c.
Proof.
  intros Hclosure Houter Hextra Hover Hreturn. fix IH 1.
  intros [handler vars conts recursive | k | c extra
         | remaining remaining_arity return_arity return_to exn_to
         | kinds return_to].
  - apply Hclosure.
    exact
      ((fix go (conts : list (continuation * cont_value))
          : Forall (fun b => P (snd b)) conts :=
          match conts with
          | [] => Forall_nil _
          | b :: conts => Forall_cons _ (IH (snd b)) (go conts)
          end)
         conts).
  - apply Houter.
  - apply Hextra. apply IH.
  - apply Hover; apply IH.
  - apply Hreturn. apply IH.
Qed.
