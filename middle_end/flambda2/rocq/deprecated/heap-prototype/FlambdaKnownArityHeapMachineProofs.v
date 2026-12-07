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

(* The proof of the statement of FlambdaKnownArityHeapMachineSpec.v, with
   the lemma that only it uses, moved here with their text unchanged from
   FlambdaKnownArityProofs.v. Not for review. *)

From Stdlib Require Import ZArith List Bool PeanoNat.
From OxCamlStdlib Require Import OxCamlLogic OxCamlOption OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaContainerTypesSpec
  FlambdaContainerTypesProofs FlambdaValueSpec FlambdaSemanticsSpec
  FlambdaSemanticsLawsProofs
  FlambdaPartialApplicationSpec FlambdaTupledSpec FlambdaHeapMachineSpec
  FlambdaTrapSpec FlambdaKnownAritySpec.
From OxCamlFlambda2 Require Import FlambdaKnownArityProofs
  FlambdaKnownArityHeapMachineSpec.
Import ListNotations.

Lemma heap_step_apply_with_kind (kind : call_kind) (ap : apply_expr)
    (vars : env) (conts : cont_env) (statics : static_env) (h : heap) :
  heap_step (Heap_state (Apply (apply_with_kind kind ap)) vars conts statics h)
  = match ap_callee ap with
    | Some callee_simple =>
      match
        eval_simple vars callee_simple, eval_simples vars (ap_args ap),
        eval_simples vars (exn_extra_simples ap)
      with
      | Some callee, Some vs, Some extra =>
        heap_call_function callee kind vs (ap_args_arity ap)
          (ap_return_arity ap) (resolve (ap_continuation ap) conts)
          (with_extra_args (resolve (ap_exn_continuation ap) conts) extra)
          statics h
      | _, _, _ => Heap_undefined
      end
    | None =>
      match
        eval_simples vars (ap_args ap),
        eval_simples vars (exn_extra_simples ap)
      with
      | Some vs, Some extra =>
        heap_run_call (fun _ => Heap_undefined)
          (shape_of_no_callee_call statics kind vs (ap_args_arity ap))
          (ap_return_arity ap) (resolve (ap_continuation ap) conts)
          (with_extra_args (resolve (ap_exn_continuation ap) conts) extra)
          statics h
      | _, _ => Heap_undefined
      end
    end.
Proof. reflexivity. Qed.

Theorem known_arity_heap_step : known_arity_heap_step_statement.
Proof.
  intros ap code_ids vars conts statics h Hkind.
  rewrite <- (apply_with_own_kind ap) at 1 3. rewrite Hkind.
  rewrite !heap_step_apply_with_kind.
  destruct (ap_callee ap) as [callee_simple | ] eqn:Hcallee_simple;
    [ | reflexivity ].
  destruct (eval_simple vars callee_simple) as [callee | ]; [ | reflexivity ].
  destruct (eval_simples vars (ap_args ap)) as [vs | ]; [ | reflexivity ].
  destruct (eval_simples vars (exn_extra_simples ap)) as [extra | ];
    [ | reflexivity ].
  unfold heap_call_function. intros Hdefined.
  rewrite
    (shape_of_call_known_unknown statics callee code_ids vs
       (ap_args_arity ap) (ap_return_arity ap));
    [ reflexivity | ].
  intros Hnone. apply Hdefined. rewrite Hnone. reflexivity.
Qed.
