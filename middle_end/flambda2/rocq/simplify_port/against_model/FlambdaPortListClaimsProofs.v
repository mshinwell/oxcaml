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


(* Proofs of the statements of FlambdaPortListClaimsSpec.v. Nothing here
   needs review but that each theorem has the statement of its name. This
   file follows no file of the compiler.

   Nothing is assumed in this file. The two contracts are premises of the
   theorems, as the statements have them: they are not theorems, and a
   list of what a theorem rests on does not show them.

   Each proof is the theorem of the port's contracts/List.v that says
   what the declared function returns under its contract, read as the
   claim: the claim asks the value only, and only if the call returns.

   THE SOURCE. This file uses the port's contracts/List.v, which holds
   FOUR DEFINITIONS THAT FOLLOW this tree's stdlib/list.ml (the head of
   that file says which lines). NONE OF THEM IS WRITTEN AGAIN HERE: the
   proofs name two theorems of that file. THE TWO CONTRACTS ARE
   PREMISES. Nothing here proves them of OCaml's [List]. *)

From SimplifyPort Require Import Port_monad Kit_laws.
From SimplifyPort.contracts Require List.
From SimplifyPortAgainstModel Require Import
  FlambdaPortIntArithOtherSideResultSpec FlambdaPortListClaimsSpec.

(* ======================================================================== *)
(* 1. The claim on the length                                               *)
(* ======================================================================== *)

Theorem length_claim_follows : length_claim_follows_statement.
Proof.
  intros Hlength A l n s. unfold wp.
  rewrite
    (SimplifyPort.contracts.List.length_returns_the_length Hlength A l n s).
  exact eq_refl.
Qed.

(* ======================================================================== *)
(* 2. The claim on the filter                                               *)
(* ======================================================================== *)

Theorem filter_map_claim_follows : filter_map_claim_follows_statement.
Proof.
  intros Hfilter A B f l Hf n s. unfold wp.
  rewrite
    (SimplifyPort.contracts.List.filter_map_of_ret_none Hfilter A B f l Hf n
       s).
  exact eq_refl.
Qed.
