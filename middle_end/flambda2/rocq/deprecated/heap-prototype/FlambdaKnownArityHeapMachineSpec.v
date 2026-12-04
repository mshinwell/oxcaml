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

(* The statement of FlambdaKnownAritySpec.v about the prototype of the heap
   (FlambdaHeapMachineSpec.v), moved here with its text unchanged. The head
   of FlambdaKnownAritySpec.v gives the account of it. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaMapSpec
  FlambdaValueSpec FlambdaSemanticsSpec FlambdaHeapMachineSpec
  FlambdaKnownAritySpec.
Import ListNotations.

(* The same of the machine with a heap (FlambdaHeapMachineSpec.v). *)
Definition known_arity_heap_step_statement : Prop :=
  ∀ (ap : apply_expr) (code_ids : option (list code_id)) (vars : env)
    (conts : cont_env) (statics : static_env) (h : heap),
    ap_call_kind ap = Indirect_known_arity code_ids ->
    heap_step (Heap_state (Apply ap) vars conts statics h) <> Heap_undefined ->
    heap_step
      (Heap_state (Apply (apply_with_kind Indirect_unknown_arity ap)) vars
         conts statics h)
    = heap_step (Heap_state (Apply ap) vars conts statics h).
