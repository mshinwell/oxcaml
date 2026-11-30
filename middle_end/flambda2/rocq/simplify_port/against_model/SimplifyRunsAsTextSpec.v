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


(* A CLAIM OF TEXT OVER A MACHINE, AT THE MACHINE OF THE TEXT: that a
   declared computation runs as a text through a reading
   ([gruns_as_text] of SimplifyMachineSpec.v, at [port_machine]) is
   [runs_as_text] of SimplifyExprContractsSpec.v; that it runs as a
   value ([gruns_as_value]) is [runs_as_text] with the return of the
   value as its text. A unit takes its
   claims of text over a machine in that form, and writes none of its
   own; at the machine of the text this statement gives them in the
   landed form.

   This file follows no file of the compiler. *)

From SimplifyPort Require Import Port_monad.
From SimplifyPortAgainstModel Require Import SimplifyExprContractsSpec
  SimplifyMachineSpec.

Definition port_runs_as_text_statement : Prop :=
  forall (A C : Type) (m : M A) (read : A -> C) (text : M C),
    runs_as_text m read text <-> gruns_as_text port_machine m read text.

(* Where the text is the return of a value. *)
Definition port_runs_as_value_statement : Prop :=
  forall (A : Type) (m : M A) (v : A),
    runs_as_text m (fun a => a) (ret v) <-> gruns_as_value port_machine m v.
