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

(* How demands on continuations compare when a handler leaves the stack.
   A demand is a continuation that an expression may go to, with the stack
   of exception handlers installed when it gets there.

   This file is to be reviewed: [trap_stack_without] and
   [demands_below], with [trap_stack] and [demands] of
   FlambdaWellFormedSpec.v. It has no statement.

   The check of trap actions (FlambdaWellFormedSpec.v) gives what an
   expression demands under a stack of handlers: [trap_demands], and
   [apply_cont_demands] for an [Apply_cont]. The two definitions are for
   lemmas about [strip_trap] and [strip_traps] (FlambdaDemoteSpec.v), which
   take out of an expression, outside its code, the trap actions that name
   a handler [k]. Such a lemma relates the demands [ds] of the expression
   under a stack [ts] and the demands [ds'] of the result under the stack
   [trap_stack_without k ts] by [demands_below (trap_stack_without k) ds ds'].
   The lemmas, including [apply_cont_demands_strip], are in
   FlambdaDemoteProofs.v, where they serve the proof that the rewrite of
   FlambdaDemoteSpec.v keeps the trap check of a whole unit. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaWellFormedSpec.

(* The stack [ts] with all occurrences of the handler [k] removed. *)
Definition trap_stack_without (k : continuation) (ts : trap_stack)
    : trap_stack :=
  filter (fun k' => negb (Pos.eqb k' k)) ts.

(* The demands [ds'] are below the demands [ds] under a map [m] of
   stacks: each demand of [ds'] is one of [ds] with its stack mapped by
   [m]. With the identity as [m], every demand of [ds'] is in [ds]. *)
Definition demands_below (m : trap_stack -> trap_stack)
    (ds ds' : demands) : Prop :=
  ∀ d' : continuation * trap_stack,
    In d' ds' ->
    ∃ d : continuation * trap_stack,
      In d ds ∧ fst d' = fst d ∧ snd d' = m (snd d).
