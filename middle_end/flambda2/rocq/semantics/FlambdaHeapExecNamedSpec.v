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

(* What a named expression does on a heap, without the read record.

   [heap_exec_named] is [exec_named] (FlambdaSemanticsLetSpec.v) without the
   read
   record, which [exec_named] gives back as it came
   (FlambdaHeapExecNamedProofs.v). Two statements of
   nominal/FlambdaLocationsMachineSpec.v are about [heap_exec_named]. *)

From OxCamlStdlib Require Import OxCamlOption.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaSemanticsSpec.

(* [eval_named] with the heap: a primitive is run by [exec_prim]
   (FlambdaHeapSpec.v) and may change the heap, and anything else leaves
   it as it came. *)
Definition heap_exec_named (statics : static_env) (h : heap) (vars : env)
    (defining_expr : named) : option (value * heap) :=
  match defining_expr with
  | Prim p args =>
    let* vs := eval_simples vars args in
    exec_prim statics h p vs
  | _ =>
    let* v := eval_named statics vars defining_expr in
    Some (v, h)
  end.
