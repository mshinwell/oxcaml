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

(* Proofs about FlambdaHeapExecNamedSpec.v. Moved here, unchanged, from
   the prototype of the heap
   (deprecated/heap-prototype/FlambdaHeapMachineProofs.v). No review
   needed. *)

From OxCamlStdlib Require Import OxCamlOption.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaSemanticsSpec
  FlambdaHeapExecNamedSpec.

(* The executor of the machine of FlambdaSemanticsSpec.v is [heap_exec_named]
   of FlambdaHeapExecNamedSpec.v, with the read record given back as it came. *)
Lemma exec_named_heap_exec_named (statics : static_env) (h : heap)
    (rd : read_record) (vars : env) (d : named) :
  exec_named statics h rd vars d
  = option_map (fun r : value * heap => (fst r, snd r, rd))
      (heap_exec_named statics h vars d).
Proof.
  destruct d as [s | p args | code slots | fslot decls slots | slot closure
    | pfrom slot closure | move_from move_to closure];
    unfold exec_named, heap_exec_named;
    try (destruct (eval_named _ _ _); reflexivity).
  destruct (eval_simples vars args) as [vs | ]; [ | reflexivity ].
  simpl. destruct (exec_prim statics h p vs) as [[v h'] | ]; reflexivity.
Qed.
