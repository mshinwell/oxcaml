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


(* Proofs of the statements of FlambdaSemanticsStepAtSpec.v. Nothing here
   needs review.

   Each definition with the location given is its definition without the
   location, but for the two allocations, which bind the location given
   where the others bind [fresh_location] of the heap. So at that
   location the two agree, by cases on the primitive, on the named
   expression and on the form of the term. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlOption OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaContainerTypesSpec
  FlambdaPrimitive FlambdaValueSpec FlambdaPrimitiveSpec FlambdaHeapSpec
  FlambdaSemanticsSpec FlambdaSemanticsStepAtSpec.
Import ListNotations.

Theorem exec_prim_at_fresh : exec_prim_at_fresh_statement.
Proof.
  intros statics h p vs. unfold exec_prim, exec_prim_at.
  destruct (forallb (argument_bound statics h) vs); [ | reflexivity ].
  destruct p as [u | b | vp | hp | rp]; try reflexivity.
  destruct hp; destruct vs; reflexivity.
Qed.

(* A named expression run at the location that [fresh_location] gives
   is the named expression. *)
Lemma exec_named_at_fresh (statics : static_env) (hp : heap)
    (rd : read_record) (vars : env) (d : named) :
  exec_named statics hp rd vars d
  = exec_named_at (fresh_location hp) statics hp rd vars d.
Proof.
  destruct d as [ | p args | | | | | ]; try reflexivity.
  cbn [exec_named exec_named_at].
  destruct (eval_simples vars args) as [vs | ]; [ | reflexivity ].
  cbv beta iota. rewrite <- exec_prim_at_fresh. reflexivity.
Qed.

Theorem step_at_fresh : step_at_fresh_statement.
Proof.
  intros [e vars conts statics hp rd].
  destruct e as [x kind d body | | | | | | | | ]; try reflexivity.
  cbn [step step_at state_heap]. unfold rule_let, rule_let_at.
  rewrite <- exec_named_at_fresh. reflexivity.
Qed.
