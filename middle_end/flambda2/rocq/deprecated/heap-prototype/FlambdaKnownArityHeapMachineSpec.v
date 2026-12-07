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

(* Calls of known arity in the prototype of the heap.

   [known_arity_heap_step_statement] is [known_arity_step_statement] of
   semantics/FlambdaKnownAritySpec.v, stated of [heap_step], the machine of
   FlambdaHeapMachineSpec.v. The head of FlambdaKnownAritySpec.v describes
   calls of known arity. The proof is in
   FlambdaKnownArityHeapMachineProofs.v. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaContainerTypesSpec
  FlambdaValueSpec FlambdaSemanticsSpec FlambdaHeapMachineSpec
  FlambdaKnownAritySpec.
Import ListNotations.

(* A call of known arity that has a step of [heap_step]: the same call with
   the kind [Indirect_unknown_arity] ([apply_with_kind]) has that step. *)
Definition known_arity_heap_step_statement : Prop :=
  ∀ (ap : apply_expr) (code_ids : option (list code_id)) (vars : env)
    (conts : cont_env) (statics : static_env) (h : heap),
    ap_call_kind ap = Indirect_known_arity code_ids ->
    heap_step (Heap_state (Apply ap) vars conts statics h) <> Heap_undefined ->
    heap_step
      (Heap_state (Apply (apply_with_kind Indirect_unknown_arity ap)) vars
         conts statics h)
    = heap_step (Heap_state (Apply ap) vars conts statics h).
