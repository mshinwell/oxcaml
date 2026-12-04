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


(* The proofs of the statements of SimplifyRunsAsTextSpec.v.

   This file follows no file of the compiler. *)

From SimplifyPort Require Import Port_monad Kit_laws.
From SimplifyPortAgainstModel Require Import SimplifyExprContractsSpec
  SimplifyMachineSpec SimplifyRunsAsTextSpec.

(* The run of the machine of the text is the run of the monad. *)
Lemma port_result_injective {A : Type} (r r' : result A) :
  port_result r = port_result r' -> r = r'.
Proof.
  destruct r, r'; cbn; intro H; inversion H; reflexivity.
Qed.

Theorem port_runs_as_text : port_runs_as_text_statement.
Proof.
  intros A C m read text. unfold runs_as_text, gruns_as_text, port_machine.
  cbn [m_run].
  split; intros H n s; specialize (H n s).
  - rewrite <- H, run_bind. destruct (run m n s); reflexivity.
  - apply port_result_injective. rewrite <- H, run_bind.
    destruct (run m n s); reflexivity.
Qed.

Theorem port_runs_as_value : port_runs_as_value_statement.
Proof.
  intros A m v. unfold runs_as_text, gruns_as_value, port_machine.
  cbn [m_run].
  split; intros H n s; specialize (H n s); rewrite run_bind in *;
    destruct (run m n s); cbn in *; try discriminate;
    inversion H; subst; reflexivity.
Qed.
