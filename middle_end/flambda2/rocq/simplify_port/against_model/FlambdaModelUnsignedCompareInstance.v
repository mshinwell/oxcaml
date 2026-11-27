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


(* A CLOSED INSTANCE of [unsigned_compare_by_signs_statement]
   (FlambdaModelUnsignedCompareSpec.v), at minus one and one. Of each
   of the two numbers [in_range tagged_width] answers [true], by
   computation, so ALL THE PREMISES of the statement are proved, and
   its conclusion at these numbers is written out: minus one is
   negative and one is not, so the right-hand side of the statement, a
   match on the two signs, comes to 1 by computation.

   The other closed instances of the statements of this folder about
   a primitive are in FlambdaModelPrimitivesInstances.v, whose head
   says what an instance is. This one is in a file of its own, in
   this folder, because it imports the pair of
   FlambdaModelUnsignedCompareSpec.v, whose Spec file is a mixed file
   with a question open at its head; the other file does not import
   that pair. No line of the compiler is written out here.

   WHAT THE INSTANCE DOES NOT SHOW. That a premise is needed. Anything
   of other numbers. Nothing here is about Simplify.

   IT HAS ONE LEMMA AND NO THEOREM. This file names the model and a
   pair of this folder that names the model only. *)

From Stdlib Require Import ZArith.
From OxCamlFlambda2 Require Import FlambdaPrimitiveModel FlambdaPrimitiveSpec.
From OxCamlFlambda2Types Require Import FlambdaSimplifyArithSpec.
From SimplifyPortAgainstModel Require Import
  FlambdaModelUnsignedCompareSpec FlambdaModelUnsignedCompareProofs.

Local Open Scope Z_scope.

(* [unsigned_compare_by_signs_statement], at minus one and one. *)
Lemma unsigned_compare_by_signs_instance :
  eval_int_comp tagged_width (Yielding_int_like_compare_functions Unsigned)
    (-1) 1
  = 1.
Proof.
  rewrite (unsigned_compare_by_signs (-1) 1);
    [ reflexivity | vm_compute; reflexivity | vm_compute; reflexivity ].
Qed.
