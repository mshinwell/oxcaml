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


(* THE CONTRACT OF THE ACCUMULATOR: one group of one claim about a
   declared function of the compiler, shared by every theorem of this
   folder that asks [DA.typing_env] of an accumulator, under the
   readings of SimplifyReadingsSpec.v. It changes no other group. The
   field has one line of what it says and one line of evidence that
   begins ASSUMED. A CONTRACT IS ASSUMED, NOT PROVED; evidence is not a
   proof. The lines are of files under middle_end/flambda2/ of the tree
   of this commit.

   This file follows no file of the compiler: the lines that it names
   as read are named, and none is taken. *)

From OxCamlFlambda2Types Require FlambdaTypingEnv.
From SimplifyPort Require Import Port_monad Kit_laws.
From SimplifyPort.decl Require Downwards_acc Downwards_env Flambda2_types.
From SimplifyPortAgainstModel Require Export SimplifyContractsSpec.

Record accumulator (R : readings) : Prop := {
  (* [DA.typing_env] of an accumulator that reads as [tenv] returns a
     typing environment that reads as [tenv]. *)
  (* ASSUMED. Read: simplify/env/downwards_acc.ml 161 ([DE.typing_env]
     of [denv]) and 114. *)
  typing_env_of_accumulator :
    forall (dacc : DA.t) (tenv : FlambdaTypingEnv.Typing_env.t),
      accumulator_reads R dacc tenv ->
      if_returns (DA.typing_env dacc) (fun te => env_reads R te tenv)
}.
