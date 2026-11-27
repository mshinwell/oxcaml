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


(* The proof of the statement of FlambdaModelUnsignedCompareSpec.v.
   Nothing here needs review but that the theorem has the statement of
   its name. This file names the model only, and it moves to the model
   with its Spec file. Nothing is assumed. *)

From Stdlib Require Import ZArith List Bool Lia.
From OxCamlStdlib Require Import OxCamlLogic.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaPrimitiveModel FlambdaPrimitiveSpec.
From OxCamlFlambda2Types Require Import FlambdaSimplifyArithSpec.
From SimplifyPortAgainstModel Require Import FlambdaModelUnsignedCompareSpec.

Local Open Scope Z_scope.

Theorem unsigned_compare_by_signs : unsigned_compare_by_signs_statement.
Proof.
  intros a b Ha Hb.
  change tagged_width with 63 in *.
  unfold in_range in Ha, Hb.
  apply andb_prop in Ha. destruct Ha as [Ha1 Ha2].
  apply andb_prop in Hb. destruct Hb as [Hb1 Hb2].
  apply Z.leb_le in Ha1, Hb1. apply Z.ltb_lt in Ha2, Hb2.
  change (63 - 1) with 62 in *.
  unfold eval_int_comp, reading, unsigned.
  destruct (Z.ltb_spec a 0) as [Hna | Hpa];
    destruct (Z.ltb_spec b 0) as [Hnb | Hpb].
  - rewrite (Z.add_comm a), (Z.add_comm b), Z.add_compare_mono_l.
    reflexivity.
  - assert (H : (a + 2 ^ 63 ?= b) = Gt) by (apply Z.compare_gt_iff; lia).
    rewrite H. reflexivity.
  - assert (H : (a ?= b + 2 ^ 63) = Lt) by (apply Z.compare_lt_iff; lia).
    rewrite H. reflexivity.
  - reflexivity.
Qed.
