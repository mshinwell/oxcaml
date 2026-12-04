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

(* The statements of three theorems, proved in SimplifyLetArmsMonoProofs.v.
   Each says that a predicate is monotone in a predicate [A] that it takes:
   if [A] implies [A'] at every argument, the predicate at [A] implies the
   predicate at [A']. README.md explains the terms reading and asks. This
   file follows no file of the compiler.

   - [later_ok_mono_statement]: [later_ok] (SimplifyStatesSpec.v), in the
     property that it asks of a call that returns.
   - [let_reads_arm_mono_statement]: [let_reads_arm]
     (SimplifyLetClausesSpec.v), the arm of a [Let] in [reads_clause], in
     the predicate that relates the body of the [Let] to its reading.
   - [let_asks_arm_mono_statement]: [let_asks_arm]
     (SimplifyLetClausesSpec.v), the arm of a [Let] in [asks_clause], in
     the predicate that it asks of the body. *)

From Simplify Require Import Port_monad Kit_laws.
From SimplifyAgainstModel Require Import SimplifyCodesSpec
  SimplifyCodesDecl SimplifyExprCorrectSpec.
From SimplifyAgainstModel Require SimplifyLetClausesSpec.

(* [later_ok] is monotone in the property [Q] that it asks of the call. *)
Definition later_ok_mono_statement : Prop :=
  forall (St : states) (s0 : ocaml_state) (cx : dcode) (A : Type)
    (x : dEl cx) (m : M A) (Q Q' : ocaml_state -> A -> ocaml_state -> Prop),
    (forall s a s', Q s a s' -> Q' s a s') ->
    later_ok St s0 x m Q -> later_ok St s0 x m Q'.

Definition let_reads_arm_mono_statement : Prop :=
  forall St Rs (A A' : reads_type),
    (forall s e m, A s e m -> A' s e m) ->
    forall s expr x kind d b,
      SimplifyLetClausesSpec.let_reads_arm St Rs A s expr x kind d b ->
      SimplifyLetClausesSpec.let_reads_arm St Rs A' s expr x kind d b.

Definition let_asks_arm_mono_statement : Prop :=
  forall St Rs Xs good (A A' : asks_type),
    (forall s dacc tenv md e m,
       A s dacc tenv md e m -> A' s dacc tenv md e m) ->
    forall s dacc tenv md expr x kind d b,
      SimplifyLetClausesSpec.let_asks_arm St Rs Xs good A s dacc tenv md
        expr x kind d b ->
      SimplifyLetClausesSpec.let_asks_arm St Rs Xs good A' s dacc tenv md
        expr x kind d b.
