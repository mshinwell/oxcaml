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

(* THE CONTRACTS OF THE WAY UP OF A [Switch] WITH REWRITES: the claims
   about the compiler that the theorem (K) of SimplifySwitchKeptSpec.v
   takes beyond the groups that it names, which it does not change.
   ONE GROUP, [kepts], of one claim in the form of the field
   [text_acr_make_rewrite] of SimplifyExprRewriteContractsSpec.v: a
   declared function runs as its Rocq text.

   A CONTRACT IS ASSUMED, NOT PROVED. Each field has one line of what
   it says and one line of evidence that begins ASSUMED. The lines of
   the OCaml original are under middle_end/flambda2/ of the tree, those
   of the Rocq text of Simplify under its folder.

   This file follows no file of the compiler. *)

From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.Apply_cont_rewrite.
From SimplifyPort.decl Require Apply_cont_rewrite.
From SimplifyPortAgainstModel Require Export SimplifyExprRewriteContractsSpec.

Record kepts (W : rewrite_readings) : Prop := {
  (* [Apply_cont_rewrite.does_nothing] runs as its text. *)
  (* ASSUMED. Text: Apply_cont_rewrite.v 102 to 119; the original:
     simplify/apply_cont_rewrite.ml 61 to 67.
     Tested outside this tree (test 62): 520 rewrites built by hand
     with the compiler's Apply_cont_rewrite.create, both answers, none
     against it; the test compares the booleans returned only, not the
     fuel, the state after or the effects. *)
  text_acr_does_nothing :
    forall rw : SimplifyPort.decl.Apply_cont_rewrite.t,
      runs_as_text (SimplifyPort.decl.Apply_cont_rewrite.does_nothing rw)
        (fun b => b)
        (SimplifyPort.Apply_cont_rewrite.does_nothing (acr_text W rw))
}.
