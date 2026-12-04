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


(* At the machine of the text, [port_machine], a claim of text over a machine
   is a claim of text of SimplifyExprContractsSpec.v. README.md explains the
   terms claim of text and machine of the text. The proofs are in
   SimplifyRunsAsTextProofs.v.

   [port_runs_as_text_statement]: [gruns_as_text port_machine m read text]
   holds if and only if [runs_as_text m read text] holds.
   [port_runs_as_value_statement]: [gruns_as_value port_machine m v] holds if
   and only if [runs_as_text m (fun a => a) (ret v)] holds.

   This file follows no file of the compiler. *)

From Simplify Require Import Port_monad.
From SimplifyAgainstModel Require Import SimplifyExprContractsSpec
  SimplifyMachineSpec.

Definition port_runs_as_text_statement : Prop :=
  forall (A C : Type) (m : M A) (read : A -> C) (text : M C),
    runs_as_text m read text <-> gruns_as_text port_machine m read text.

(* The reading is the identity, and the text returns [v]. *)
Definition port_runs_as_value_statement : Prop :=
  forall (A : Type) (m : M A) (v : A),
    runs_as_text m (fun a => a) (ret v) <-> gruns_as_value port_machine m v.
