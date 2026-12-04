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

(* THE ARMS OF A [Let] ARE MONOTONE in the predicate of the recursion:
   the statements of the theorems of SimplifyLetArmsMonoProofs.v
   ([later_ok_mono], [let_reads_arm_mono], [let_asks_arm_mono]), the
   statements of the lemmas of SimplifyExprCorrectProofs.v that they
   were. Statements only.

   This file follows no file of the compiler. *)

From SimplifyPort Require Import Port_monad Kit_laws.
From SimplifyPortAgainstModel Require Import SimplifyCodesSpec
  SimplifyCodesDecl SimplifyExprCorrectSpec.
From SimplifyPortAgainstModel Require SimplifyLetClausesSpec.

(* A call asked after a state gives more of a larger property. *)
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
