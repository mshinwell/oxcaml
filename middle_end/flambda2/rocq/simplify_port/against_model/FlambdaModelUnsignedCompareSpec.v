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


(* THE UNSIGNED COMPARISON OF TWO TAGGED IMMEDIATES, BY THEIR SIGNS. A
   lemma of the model.

   THIS FILE NAMES THE MODEL ONLY, and no file of Simplify in Rocq. It
   is in this folder, with a question open at its head (the comment
   above). Its statement is about [eval_int_comp] of the model's
   semantics/FlambdaPrimitiveSpec.v, and its owner is the owner of that
   file. It names [tagged_width] of the model's
   simplify/FlambdaSimplifyArithSpec.v: its place in the model is
   beside that file.

   This file is to be reviewed: the one statement.

   The model compares two integers as unsigned by their unsigned
   readings at a width (FlambdaPrimitiveSpec.unsigned: a negative
   integer is read as itself plus two to the width). The compiler
   compares them by their signs
   (middle_end/flambda2/simplify/number_adjuncts.ml,
   [compare_unsigned_generic]): a negative number is above one that is
   not, and two numbers of one sign are compared as signed.
   - [unsigned_compare_by_signs_statement]: on two integers in the
     range of the tagged immediates the two are one: the model's
     comparison as unsigned, where it behaves as the compare functions
     do, is 1 where only the first is negative, -1 where only the
     second is, and the comparison as signed otherwise.

   The proof is in FlambdaModelUnsignedCompareProofs.v, which needs no
   review. *)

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
