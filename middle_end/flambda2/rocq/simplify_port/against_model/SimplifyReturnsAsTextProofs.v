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

(* WHERE A CALL RETURNS, ITS TEXT RETURNS THE READING OF THE ANSWER: THE
   PROOF OF THE STATEMENT OF SimplifyReturnsAsTextSpec.v, that at the
   machine of the text the form over the monad and the form over a
   machine are one. The text below was a part (its part 2) of the file
   SimplifyBlockSetBoundStatesPremiseProofs.v of the unit of
   [simplify_block_set]. It is in a file of this name because its
   statement is a definition of SimplifyReturnsAsTextSpec.v.

   This file follows no file of the compiler. *)

From SimplifyPort Require Import Port_monad Kit_laws.
From SimplifyPortAgainstModel Require Import SimplifyReturnsAsTextSpec.

(* ======================================================================== *)
(* 2. A claim that a call returns as its text, at the machine of the text   *)
(* ======================================================================== *)

(* A run at the machine of the text returns where the run of the monad
   returns. *)
Lemma bs_run_returned {A : Type} (m : M A) (n : nat) (s : ocaml_state)
    (a : A) (s' : ocaml_state) :
  m_run port_machine A m n s = GReturned a s' ->
  Port_monad.run m n s = Returned a s'.
Proof.
  cbn [m_run port_machine].
  destruct (Port_monad.run m n s) as [a0 s0 | e s0 | ]; simpl; intro H;
    [ | discriminate H | discriminate H ].
  injection H as -> ->. reflexivity.
Qed.

Lemma bs_run_of_returned {A : Type} (m : M A) (n : nat) (s : ocaml_state)
    (a : A) (s' : ocaml_state) :
  Port_monad.run m n s = Returned a s' ->
  m_run port_machine A m n s = GReturned a s'.
Proof.
  intro H. cbn [m_run port_machine]. rewrite H. reflexivity.
Qed.

Theorem bs_returns_as_text_iff : port_returns_as_text_iff_statement.
Proof.
  intros St cx A C x m read text. split.
  - intros H n s a s' Hok Hheld Hr.
    apply bs_run_of_returned.
    exact (H n s a s' Hok Hheld (bs_run_returned _ _ _ _ _ Hr)).
  - intros H n s a s' Hok Hheld Hr.
    apply bs_run_returned.
    exact (H n s a s' Hok Hheld (bs_run_of_returned _ _ _ _ _ Hr)).
Qed.
