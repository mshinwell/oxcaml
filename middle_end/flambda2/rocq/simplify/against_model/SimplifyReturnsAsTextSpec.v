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



(* This file defines the form of a claim that a call returns as its text,
   another computation. From a state [s] with [ok] that holds [x], at every
   fuel: if the call [m] returns [a] at the state [s'], then [text s] returns
   [read s' a] at [s'], at the same fuel. The claim goes one way and is about
   returns only. The answer is read at the state after, because the state
   before need not hold it, and readings follow the states only for held
   values. Theorems take claims of this form about declared functions as
   premises.

   [greturns_as_text] is the form over a machine and over codes, and
   [returns_as_text] the form over the monad of the Rocq text of Simplify;
   [port_returns_as_text_iff_statement] says that they are equivalent at the
   machine of the text. README.md explains the terms the form of the states,
   [ok], held, machine, codes and Rocq text of Simplify. *)

From Simplify Require Import Port_monad Kit_laws.
From SimplifyAgainstModel Require Export SimplifyMachineSpec
  SimplifyCodesSpec SimplifyCodesDecl SimplifyStatesSpec.

(* Over a machine and over codes. *)
Definition greturns_as_text {O : Type} {El_o : O -> Type} {O1 : Type}
    {El_o1 : O1 -> Type -> Type} {MC : machine}
    (St : @gstates O El_o O1 El_o1 MC) {X A C : Type}
    {CX : Coded O El_o O1 El_o1 X} (x : X) (m : m_comp MC A)
    (read : m_state MC -> A -> C) (text : m_state MC -> m_comp MC C)
    : Prop :=
  forall (n : nat) (s : m_state MC) (a : A) (s' : m_state MC),
    gok St s -> gheld St s x -> m_run MC A m n s = GReturned a s' ->
    m_run MC C (text s) n s = GReturned (read s' a) s'.

(* Over the monad of Simplify's Rocq text. *)
Definition returns_as_text (St : states) {X A C : Type} {CX : dcoded X}
    (x : X) (m : M A) (read : ocaml_state -> A -> C)
    (text : ocaml_state -> M C) : Prop :=
  forall (n : nat) (s : ocaml_state) (a : A) (s' : ocaml_state),
    ok St s -> held St s x -> run m n s = Returned a s' ->
    run (text s) n s = Returned (read s' a) s'.

(* At the machine of the text, the two forms are equivalent. Proved in
   SimplifyReturnsAsTextProofs.v ([bs_returns_as_text_iff]) and
   SimplifyJoinDefineStatesProofs.v ([port_returns_as_text_iff]). *)
Definition port_returns_as_text_iff_statement : Prop :=
  forall (St : states) (cx : dcode) (A C : Type) (x : dEl cx) (m : M A)
    (read : ocaml_state -> A -> C) (text : ocaml_state -> M C),
    returns_as_text St x m read text <-> greturns_as_text St x m read text.
