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


(* Two claims about OCaml's [List] follow from two contracts of the port.
   The claims are [length_is_length] and [filter_map_of_none] of
   FlambdaPortIntArithOtherSideResultSpec.v, premises of five of the
   statements of that file. The contracts are [length_is_its_text] and
   [filter_map_is_its_text] of the port's contracts/List.v. That file
   writes both functions from this tree's stdlib/list.ml in the port's monad,
   and each contract says that the declared function runs as its text: at
   every fuel and from every state, the run of the declared function has
   the result of the run of the text. A contract thus fixes the outcome of
   the run, and a claim says only what the call returns, if it returns.
   README.md explains the terms contract and the port.

   The file names nothing of the model. It is in this folder because the
   two claims are definitions of this folder. The proofs are in
   FlambdaPortListClaimsProofs.v.

   1. [length_claim_follows_statement]: [length_is_its_text] gives
      [length_is_length].
   2. [filter_map_claim_follows_statement]: [filter_map_is_its_text] gives
      [filter_map_of_none]. *)

From Simplify.contracts Require List.
From SimplifyAgainstModel Require Import
  FlambdaPortIntArithOtherSideResultSpec.

(* [Simplify.contracts.List] is the port's file of the contracts of [List].
   Its name is written in full because this folder also sees the declared
   [List] (decl/List.v) and Rocq's. *)

(* ======================================================================== *)
(* 1. The claim on the length                                               *)
(* ======================================================================== *)

(* Under [length_is_its_text], the declared [List.length], if it returns,
   returns [Z.of_nat] of Rocq's length of the list, for every type and every
   list. The port reads OCaml's [int] as Rocq's [Z], which does not wrap. *)
Definition length_claim_follows_statement : Prop :=
  Simplify.contracts.List.length_is_its_text -> length_is_length.

(* ======================================================================== *)
(* 2. The claim on the filter                                               *)
(* ======================================================================== *)

(* Under [filter_map_is_its_text], the declared [List.filter_map], with a
   function that is [ret None] on every element of the list, returns the
   empty list if it returns. *)
Definition filter_map_claim_follows_statement : Prop :=
  Simplify.contracts.List.filter_map_is_its_text -> filter_map_of_none.
