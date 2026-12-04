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

(* The theorem in SimplifySwitchKeptSpec.v assumes the contract in [kepts]
   for the way up of a [Switch] with rewrites. README.md explains the terms
   contract, Rocq text of Simplify and runs as a text.

   The group [kepts] has one field, an unproved claim of the same form as
   [text_acr_make_rewrite] (SimplifyExprRewriteContractsSpec.v): a declared
   function runs as its Rocq text. Lines of the OCaml source are under
   middle_end/flambda2/ of the tree, those of the Rocq text under
   simplify/.

   This file follows no file of the compiler. *)

From Simplify Require Import Port_monad Kit_laws.
Require Simplify.Apply_cont_rewrite.
From Simplify.decl Require Apply_cont_rewrite.
From SimplifyAgainstModel Require Export SimplifyExprRewriteContractsSpec.

Record kepts (W : rewrite_readings) : Prop := {
  (* [Apply_cont_rewrite.does_nothing] runs as its text on the record
     [acr_text W rw]. Text: Apply_cont_rewrite.v 102 to 119; the original:
     simplify/apply_cont_rewrite.ml 61 to 67. *)
  text_acr_does_nothing :
    forall rw : Simplify.decl.Apply_cont_rewrite.t,
      runs_as_text (Simplify.decl.Apply_cont_rewrite.does_nothing rw)
        (fun b => b)
        (Simplify.Apply_cont_rewrite.does_nothing (acr_text W rw))
}.
