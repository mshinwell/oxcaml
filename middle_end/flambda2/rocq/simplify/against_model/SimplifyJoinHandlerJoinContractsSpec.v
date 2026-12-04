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

(* The statements about [compute_handler_env] in SimplifyJoinHandlerJoinSpec.v
   and SimplifyJoinHandlerJoinNWaySpec.v assume [timed_calls]. When the
   handler environment is built from the environment at the fork (the
   [Let_cont]), [compute_handler_env] uses [Profile.record_call] on the
   branch that makes a join. README.md explains the terms contract and Rocq
   text of Simplify.

   The group has one field, an unproved claim about [Profile.record_call] of
   the compiler. The field cites the lines of utils/profile.ml that were
   read; this file transcribes none of them. *)

From Stdlib Require Import ZArith List String.
From Simplify Require Import Port_monad Kit_laws.
From Simplify.decl Require Profile.
From SimplifyAgainstModel Require Export FlambdaPortIntArithInvalidSpec.
Import ListNotations.

(* ======================================================================== *)
(* 1. A call that is timed                                                  *)
(* ======================================================================== *)

Record timed_calls : Prop := {
  (* If every value that [f] returns on the unit value satisfies [Q], so does
     every value that [Profile.record_call] returns on [f]. Evidence:
     utils/profile.ml lines 105 to 142 call the function once and return its
     result, with no timer when the list of profile columns is empty (lines
     105 to 106) and under a timer otherwise. *)
  record_call_returns :
    forall (A : Type) (accumulate : option bool) (name : string)
      (f : unit -> M A) (Q : A -> Prop),
      if_returns (f tt) Q ->
      if_returns (Simplify.decl.Profile.record_call accumulate name f) Q
}.
