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

(* The proofs of the statements of SimplifyApplyContGoodSpec.v. Nothing
   here needs review but that each theorem has the statement of its
   name. Nothing is assumed. *)

From SimplifyPortAgainstModel Require Import FlambdaModelExitsSpec
  SimplifyApplyContGoodSpec.

Theorem valid_with_tags_meet_valued : valid_with_tags_meet_valued_statement.
Proof. intros tenv statics valuation [Hv Ht]. exact (conj Hv Ht). Qed.

Theorem valid_with_tags_kept_by_meets : valid_with_tags_kept_by_meets_statement.
Proof.
  intros tenv tenv' statics valuation valuation' _ _ _ _ Ht' [Hv _].
  exact (conj Hv Ht').
Qed.

Theorem always_tags_kept_by_meets : always_tags_kept_by_meets_statement.
Proof.
  intros tenv tenv' statics valuation valuation' _ _ _ _ Ht' _.
  split; [exact I | exact Ht'].
Qed.
