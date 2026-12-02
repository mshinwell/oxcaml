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

(* The stack of exception handlers without one of them, and demands
   that are below others under a map of stacks.

   This file is to be reviewed: [trap_stack_without] and
   [demands_below], with [trap_stack] and [demands] of
   FlambdaWellFormedSpec.v. It has no statement.

   The check of trap actions (FlambdaWellFormedSpec.v) gives what an
   expression demands under a stack of handlers ([trap_demands]; for
   an [Apply_cont], [apply_cont_demands]). The two definitions are for
   a statement about an expression from which the trap actions that
   name a handler [k] are taken out (FlambdaDemoteSpec.strip_trap,
   FlambdaDemoteSpec.strip_traps): such a statement gives the demands
   of what is left under the stack without [k],
   [trap_stack_without k ts], and says that they are below those of
   the expression under that map of stacks,
   [demands_below (trap_stack_without k) ds ds'].

   Neither definition occurs in a statement of FlambdaDemoteSpec.v.
   Its proof of preservation of the whole-unit trap check uses
   lemmas of FlambdaDemoteProofs.v stated with these definitions,
   including [apply_cont_demands_strip]. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaWellFormedSpec.

(* The stack [ts] with all occurrences of the handler [k] removed. *)
Definition trap_stack_without (k : continuation) (ts : trap_stack)
    : trap_stack :=
  filter (fun k' => negb (Pos.eqb k' k)) ts.

(* The demands [ds'] are below the demands [ds] under a map [m] of
   stacks: each demand of [ds'] is one of [ds] with its stack mapped.
   With the identity, it is that [ds'] is among [ds]. *)
Definition demands_below (m : trap_stack -> trap_stack)
    (ds ds' : demands) : Prop :=
  ∀ d' : continuation * trap_stack,
    In d' ds' ->
    ∃ d : continuation * trap_stack,
      In d ds ∧ fst d' = fst d ∧ snd d' = m (snd d).
