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



(* WHERE A CALL RETURNS, ITS TEXT
   RETURNS THE READING OF THE ANSWER: the form of a claim that a
   computation, WHERE IT RETURNS from a state of a record of states
   that holds its input, returns as another computation (its text),
   through a reading of each state. Over a machine and over codes
   ([greturns_as_text]) and over the monad of Simplify's Rocq text
   ([returns_as_text]); at the machine of the text the two are one
   ([port_returns_as_text_iff_statement]; proved in
   SimplifyJoinDefineTextProofs.v).

   A LOCAL FORM OF THIS UNIT, NOT THE KIT'S. Base 5 of the kit has one
   form of a claim of text, asked at every fuel and from every state
   ([gruns_as_text], SimplifyMachineSpec.v). A DRAFT of a later base
   (kitc-draft-fold-3) has a guarded one, [runs_from] with
   [gruns_from]: from a state with [ok] that holds the input, at
   every fuel, THE RUN OF THE CALL IS THE RUN OF THE TEXT that the
   state gives. THIS FORM HAS THE SAME GUARDS AND DIFFERS IN TWO WAYS.
   - It is of a RETURN only, and one way: where the call returns,
     the text returns. [runs_from] asks equal runs: a return, a
     raise and a run out of fuel alike, both ways.
   - THE ANSWER IS READ, AT THE STATE AFTER: the call answers a value
     of one type, the text a value of another, and [read s' a] is
     what the answer reads as at the state after. [runs_from] has
     the call and the text answer one type, and no reading.
   Where the call and the text answer one type and the reading is
   the identity, [runs_from] gives this form. Where the answer must
   be read at the state after (a declared environment, read as the
   record of its text), [runs_from] as it is cannot say the claim.

   THE FORM. From a state [s] with [ok] that holds [x]: if the call
   [m] returns [a] at the state [s'], then the text, given what is
   read at [s], returns at [s'] what [a] reads as AT [s'], WITH THE
   SAME FUEL. A ONE-WAY SIMULATION OF A RETURN, from the same state
   to the same state. It says nothing of an exception or of a run
   that is out of fuel; it does not say that the call returns; it
   has no converse; a return of the text at another fuel does not
   satisfy it.

   WHY THE ANSWER IS READ AT THE STATE AFTER. The state before NEED
   NOT hold a fresh answer: a value that the call returns may be
   held at the state before, or not. A law that a reading follows
   the states is of a value held; so, of an answer that the state
   before does not hold, no such law carries a reading at the state
   before to the state after, where the answer is used. This form
   reads the answer at the state after, and so covers both.

   A CLAIM OF THIS FORM IS ASSUMED where a theorem takes it of a
   declared function of Simplify's Rocq text and of the text of that
   function. NO INSTANCE IS ESTABLISHED FOR THE INTENDED OPAQUE
   DECLARED FUNCTIONS: the run of a declared function is defined (a
   function of a fuel and a state) and not characterized, and the
   claim compares it with the run of a text. The form itself is
   generic in the call, the reading and the text; that it can be
   shown at a toy machine is for the joint Example of the unit that
   takes it. (IN THE UNIT IN WHICH THIS FILE WAS FIRST SEALED,
   define-params-codes-1, that Example was not built. IN THE CUTS
   OF THE UNIT OF ONE INLINABLE USE, handler-one-use-codes-1 to 3,
   AND IN THOSE ONLY, this file is sealed with one: there the two
   claims of text of the definition of the parameters, which are
   of this form, are proved of a toy text and a toy call in
   SimplifyJoinHandlerOneUseJointExample.v,
   [joint_define_text_claims]. THAT EXAMPLE IS NOT AMONG THE FILES
   OF A UNIT THAT CARRIES THIS FILE WITHOUT IT (the units of the
   unknown types and of the handler with no join), and it shows
   nothing of the claims of text of those units.)

   This file follows no file of the compiler. *)

From SimplifyPort Require Import Port_monad Kit_laws.
From SimplifyPortAgainstModel Require Export SimplifyMachineSpec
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

(* At the machine of the text the two are one. *)
Definition port_returns_as_text_iff_statement : Prop :=
  forall (St : states) (cx : dcode) (A C : Type) (x : dEl cx) (m : M A)
    (read : ocaml_state -> A -> C) (text : ocaml_state -> M C),
    returns_as_text St x m read text <-> greturns_as_text St x m read text.
