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

(* CR mshinwell: the right-hand side of
   unsigned_compare_by_signs_statement (the match on the two signs)
   writes out, in the model's operations and with two arms joined, the
   cases of compare_unsigned_generic in
   middle_end/flambda2/simplify/number_adjuncts.ml (187-195; Git blob
   52f4c782af5d40a6c8cfc343a7fa9c1881d76106), a file under the
   compiler's licence (LGPL-2.1 with the special exception on linking,
   the file LICENSE at the root of this repository). The remainder is
   written for these proofs: the rest of the statement and the
   comments. The head above is the MIT head of this folder. For this
   mixed file, which notice should it carry: the donor's head, this
   one, or both with separately scoped notices? *)


(* The unsigned comparison of two tagged immediates, by their signs. This
   file holds one lemma of the model, about [eval_int_comp]
   (semantics/FlambdaPrimitiveSpec.v) at [tagged_width]
   (deprecated/simplify/FlambdaSimplifyArithSpec.v); it names no file of the
   Rocq text of Simplify. README.md explains the terms model and Rocq text of
   Simplify. The proof is in FlambdaModelUnsignedCompareProofs.v.

   The model compares two integers as unsigned by their unsigned values at a
   width ([unsigned]: a negative integer plus two to the width). The compiler
   compares them by their signs ([compare_unsigned_generic],
   middle_end/flambda2/simplify/number_adjuncts.ml): a negative number is
   above one that is not, and two numbers of one sign compare as signed.

   [unsigned_compare_by_signs_statement] states that the two agree on two
   integers in the range of the tagged immediates: the model's unsigned
   comparison, in the form that behaves as the compare functions do, is 1
   where only the first is negative, -1 where only the second is, and the
   signed comparison otherwise. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaPrimitiveModel FlambdaPrimitiveSpec.
From OxCamlFlambda2Types Require Import FlambdaSimplifyArithSpec.

Local Open Scope Z_scope.

Definition unsigned_compare_by_signs_statement : Prop :=
  ∀ a b : Z,
    in_range tagged_width a = true ->
    in_range tagged_width b = true ->
    eval_int_comp tagged_width (Yielding_int_like_compare_functions Unsigned)
      a b
    = match a <? 0, b <? 0 with
      | true, false => 1
      | false, true => -1
      | true, true | false, false =>
        eval_int_comp tagged_width
          (Yielding_int_like_compare_functions Signed) a b
      end.
