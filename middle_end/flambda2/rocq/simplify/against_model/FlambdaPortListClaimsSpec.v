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


(* TWO CLAIMS ABOUT OCaml'S [List] FOLLOW FROM TWO CONTRACTS OF THE PORT.
   The claims are [length_is_length] and [filter_map_of_none] of
   FlambdaPortIntArithOtherSideResultSpec.v: premises of five of its
   statements (1, 2, 3, 6 and 7). The contracts are [length_is_its_text]
   and [filter_map_is_its_text] of the port's contracts/List.v. Each
   says that a declared function RUNS AS A TEXT that that file gives: the
   function of this tree's stdlib/list.ml, written in the port's monad.

   NOTHING OF THE MODEL IS IN THIS FILE. It is about two declarations of
   the port and about two contracts of the port. It is in this folder
   because the two claims are definitions of this folder, which the
   port's own build does not read.

   This file is to be reviewed: the two statements. The proofs are in
   FlambdaPortListClaimsProofs.v. Read README.md of this folder, and of
   the port contracts/README.md and contracts/List.v, first. This file
   follows no file of the compiler.

   THE SOURCE. This file uses the port's contracts/List.v, which holds
   FOUR DEFINITIONS THAT FOLLOW this tree's stdlib/list.ml (the head of
   that file says which lines). NONE OF THEM IS WRITTEN AGAIN HERE: this
   file names two contracts of that file, and no line of stdlib/list.ml
   is in it. IT USES THE TWO CONTRACTS AS PREMISES. It does not prove
   them of OCaml's [List].

   WHAT IS STATED.
   1. [length_claim_follows_statement]. If the declared [List.length]
      runs as its text, then, for every type and every list: if the call
      returns, it returns the length of the list.
   2. [filter_map_claim_follows_statement]. If the declared
      [List.filter_map] runs as its text, then, with a function that IS
      [ret None] on every element of the list: if the call returns, it
      returns the empty list.

   WHAT CHANGES BY THIS FILE, AND WHAT DOES NOT.
   - THE FIVE STATEMENTS ARE NOT TOUCHED. They keep the two claims as
     premises. A reader who takes the two contracts has the two claims by
     the two theorems of this file.
   - WHAT IS GAINED. A claim was a sentence about the library that a
     reader compared with the library's text by reading. It is now a
     lemma about a text that stands in the port (contracts/List.v, its
     first part), and what stays to be trusted of each function is ONE
     sentence: the declared function runs as that text.
   - WHAT IS NOT GAINED: LESS TO ASSUME. A CONTRACT IS STRONGER THAN ITS
     CLAIM. It is an equality of runs: at every fuel and from every
     state, the run of the declared function has the result of the run
     of the text. So with the value it fixes the state after the call,
     the exception of a run that raises, and when a run is out of fuel.
     The claim says what is returned, if the call returns. (A contract
     is not a statement of how the declared function is implemented, or
     of a trace of its calls.) contracts/List.v says this in full.
   - THE BOUND STAYS. decl/List.v declares the two functions from the
     compiled interface of the standard library of the OCaml that built
     the compiler, and not from this tree's stdlib/. Nothing says that
     the library that a build links is this text. A contract is a
     premise, and that it is true of OCaml's function is proved nowhere.
   - THE INTEGERS. The port reads OCaml's [int] as Rocq's [Z], which
     does not wrap. So the length of statement 1 is [Z.of_nat] of Rocq's
     length for a list of any length; it is not a law of the machine's
     integers.

   WHAT THE TARGET PRINTS OF THESE TWO. The claim, unfolded: it is a
   definition of a Spec file of this folder. THE CONTRACT BY ITS NAME: it
   is a definition of contracts/List.v, which the target does not
   unfold. Read it there.

   WHAT IS NOT SAID. Nothing of another function of [List]. Nothing of
   the two other claims of FlambdaPortIntArithOtherSideResultSpec.v (the
   two makers of a term): they stay claims. Not that a contract is true.
   And the claims are of the form [if_returns]: nothing of a run that
   raises or is out of fuel is in a conclusion here, though the
   contracts say more. *)

From SimplifyPort.contracts Require List.
From SimplifyPortAgainstModel Require Import
  FlambdaPortIntArithOtherSideResultSpec.

(* THE NAMES. [SimplifyPort.contracts.List] is the port's file of the
   contracts of [List]; it is written whole, since this folder also sees
   the declared [List] (decl/List.v) and Rocq's. [length_is_length] and
   [filter_map_of_none] are the two claims of
   FlambdaPortIntArithOtherSideResultSpec.v, as they are. *)

(* ======================================================================== *)
(* 1. The claim on the length                                               *)
(* ======================================================================== *)

(* If the declared [List.length] runs as the text of [length]
   ([length_is_its_text]), the claim [length_is_length] holds: for every
   type and every list, [List.length], if it returns, returns [Z.of_nat]
   of Rocq's length of the list. *)
Definition length_claim_follows_statement : Prop :=
  SimplifyPort.contracts.List.length_is_its_text -> length_is_length.

(* ======================================================================== *)
(* 2. The claim on the filter                                               *)
(* ======================================================================== *)

(* If the declared [List.filter_map] runs as the text of [filter_map]
   ([filter_map_is_its_text]), the claim [filter_map_of_none] holds: with
   a function that is [ret None] on every element of the list,
   [List.filter_map], if it returns, returns the empty list. *)
Definition filter_map_claim_follows_statement : Prop :=
  SimplifyPort.contracts.List.filter_map_is_its_text -> filter_map_of_none.
