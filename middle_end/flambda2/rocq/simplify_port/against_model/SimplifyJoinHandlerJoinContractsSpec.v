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

(* THE CONTRACT OF THE CALL THAT IS TIMED: one claim about the compiler
   that the theorem about [compute_handler_env] in the case that
   starts from the environment of the fork
   (SimplifyJoinHandlerJoinSpec.v) takes, for the side on which a
   join is made, beside the groups that the theorems before it take.
   ONE NEW GROUP: [timed_calls]. It changes no other group.

   A CONTRACT IS ASSUMED, NOT PROVED. The field has one line of what
   it says and one line of evidence that begins ASSUMED. The lines of
   the OCaml original are under the tree of this commit (utils/ is at
   its root).

   THE FIELD IS NO CLAIM THAT A FUNCTION RETURNS. It says what holds
   of what a function returns, wherever it returns.
   LIMITS: those of SimplifyContractsSpec.v.

   This file follows no file of the compiler: the lines that it names
   as read are named, and none is taken.

   WHICH JOIN AND WHICH MEET are meant in this file: README.md of this
   folder, at those words. *)

From Stdlib Require Import ZArith List String.
From SimplifyPort Require Import Port_monad Kit_laws.
From SimplifyPort.decl Require Profile.
From SimplifyPortAgainstModel Require Export FlambdaPortIntArithInvalidSpec.
Import ListNotations.

(* ======================================================================== *)
(* 1. A call that is timed                                                  *)
(* ======================================================================== *)

Record timed_calls : Prop := {
  (* [Profile.record_call] returns only what its function returns:
     what holds of what the function returns on the unit value,
     wherever it returns, holds of what the call returns. *)
  (* ASSUMED. Read: utils/profile.ml 105 to 142 (it calls the function
     once and returns its result: with no timer where the profile has
     no column, 105 to 106; under a timer otherwise). Tested: by a test
     outside this tree, on 27 November 2026: the compiler's
     [Profile.record_call] against the function alone, on 3 functions
     built by hand, with [accumulate] absent, true and false: the same
     value or the same exception in 9 of 9, the function called once
     in 9; a control (another function) differs. ONLY THE BRANCH WITH
     NO TIMER WAS EXERCISED: the profile had no column in that process
     (the tester's reading of the text: the columns are none at the
     start and the test sets none; the test does not print it). Not a
     run of Simplify on a term. *)
  record_call_returns :
    forall (A : Type) (accumulate : option bool) (name : string)
      (f : unit -> M A) (Q : A -> Prop),
      if_returns (f tt) Q ->
      if_returns (SimplifyPort.decl.Profile.record_call accumulate name f) Q
}.
