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


(* This file declares the group of contracts [accumulator], which has one
   field, [typing_env_of_accumulator], about the declared function
   [DA.typing_env]. Several theorems share this group. README.md explains
   the terms contract, declared function, reading and accumulator.

   The field is an unproved claim: if [accumulator_reads R dacc tenv] holds
   (SimplifyReadingsSpec.v), a typing environment that [DA.typing_env dacc]
   returns has [tenv] as a reading.

   The field cites the compiler lines that were read, in files under
   middle_end/flambda2/ at this commit. The file does not follow a
   compiler source file and takes no line from one. *)

From OxCamlFlambda2Types Require FlambdaTypingEnv.
From Simplify Require Import Port_monad Kit_laws.
From Simplify.decl Require Downwards_acc Downwards_env Flambda2_types.
From SimplifyAgainstModel Require Export SimplifyContractsSpec.

Record accumulator (R : readings) : Prop := {
  (* If [accumulator_reads R dacc tenv] holds, a typing environment that
     [DA.typing_env dacc] returns has [tenv] as a reading. Read:
     simplify/env/downwards_acc.ml 161 ([DE.typing_env] of [denv]) and 114. *)
  typing_env_of_accumulator :
    forall (dacc : DA.t) (tenv : FlambdaTypingEnv.Typing_env.t),
      accumulator_reads R dacc tenv ->
      if_returns (DA.typing_env dacc) (fun te => env_reads R te tenv)
}.
