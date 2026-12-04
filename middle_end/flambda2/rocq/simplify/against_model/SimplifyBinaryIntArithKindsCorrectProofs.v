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

(* The proofs of the six statements of
   SimplifyBinaryIntArithKindsCorrectSpec.v. Nothing here needs review but
   that each theorem has the statement of its name. Nothing is assumed in
   this file: the readings, the groups of claims and the premises of each
   statement are premises of the theorem. Each theorem is the lemma
   [simplify_ok] of the file of lemmas of its kind
   (SimplifyBinaryIntArith<Kind>Lemmas.v), at the inputs of the
   statement. This file follows no file of the compiler. *)

From SimplifyPort Require Import Port_monad Kit_laws.
From SimplifyPortAgainstModel Require Import SimplifyStatesSpec
  SimplifyStatesProofs SimplifyBinaryIntArithKindsCorrectSpec.
From SimplifyPortAgainstModel Require
  SimplifyBinaryIntArithNakedImmediateLemmas
  SimplifyBinaryIntArithInt8Lemmas
  SimplifyBinaryIntArithInt16Lemmas
  SimplifyBinaryIntArithInt32Lemmas
  SimplifyBinaryIntArithInt64Lemmas
  SimplifyBinaryIntArithNativeintLemmas.

Theorem binary_int_arith_naked_immediate_correct : binary_int_arith_naked_immediate_correct_statement.
Proof.
  intros Hk1 Hk2 starts Rs Xs Nk HF HX HN HS HL HM HC HH HP HK op dacc term
    dbg arg1 arg1_ty arg2 arg2_ty x tenv arg1_m ty1_m arg2_m ty2_m Q d Hfits
    Hty1 Hty2 Hwf1 Hwf2 Hkd1 Hkd2 n s0 Hok0 Hstart Hheld.
  pose proof (SimplifyBinaryIntArithNakedImmediateLemmas.L starts) as Ls.
  held_split Ls.
  eapply SimplifyBinaryIntArithNakedImmediateLemmas.simplify_ok; eassumption.
Qed.

Theorem binary_int_arith_int8_correct : binary_int_arith_int8_correct_statement.
Proof.
  intros Hk1 Hk2 starts Rs Xs Nk HF HX HN HS HL HM HC HH HP HK op dacc term
    dbg arg1 arg1_ty arg2 arg2_ty x tenv arg1_m ty1_m arg2_m ty2_m Q d Hfits
    Hty1 Hty2 Hwf1 Hwf2 Hkd1 Hkd2 n s0 Hok0 Hstart Hheld.
  pose proof (SimplifyBinaryIntArithInt8Lemmas.L starts) as Ls.
  held_split Ls.
  eapply SimplifyBinaryIntArithInt8Lemmas.simplify_ok; eassumption.
Qed.

Theorem binary_int_arith_int16_correct : binary_int_arith_int16_correct_statement.
Proof.
  intros Hk1 Hk2 starts Rs Xs Nk HF HX HN HS HL HM HC HH HP HK op dacc term
    dbg arg1 arg1_ty arg2 arg2_ty x tenv arg1_m ty1_m arg2_m ty2_m Q d Hfits
    Hty1 Hty2 Hwf1 Hwf2 Hkd1 Hkd2 n s0 Hok0 Hstart Hheld.
  pose proof (SimplifyBinaryIntArithInt16Lemmas.L starts) as Ls.
  held_split Ls.
  eapply SimplifyBinaryIntArithInt16Lemmas.simplify_ok; eassumption.
Qed.

Theorem binary_int_arith_int32_correct : binary_int_arith_int32_correct_statement.
Proof.
  intros Hk1 Hk2 starts Rs Xs Nk HF HX HN HS HL HM HC HH HP HK op dacc term
    dbg arg1 arg1_ty arg2 arg2_ty x tenv arg1_m ty1_m arg2_m ty2_m Q d Hfits
    Hty1 Hty2 Hwf1 Hwf2 Hkd1 Hkd2 n s0 Hok0 Hstart Hheld.
  pose proof (SimplifyBinaryIntArithInt32Lemmas.L starts) as Ls.
  held_split Ls.
  eapply SimplifyBinaryIntArithInt32Lemmas.simplify_ok; eassumption.
Qed.

Theorem binary_int_arith_int64_correct : binary_int_arith_int64_correct_statement.
Proof.
  intros Hk1 Hk2 starts Rs Xs Nk HF HX HN HS HL HM HC HH HP HK op dacc term
    dbg arg1 arg1_ty arg2 arg2_ty x tenv arg1_m ty1_m arg2_m ty2_m Q d Hfits
    Hty1 Hty2 Hwf1 Hwf2 Hkd1 Hkd2 n s0 Hok0 Hstart Hheld.
  pose proof (SimplifyBinaryIntArithInt64Lemmas.L starts) as Ls.
  held_split Ls.
  eapply SimplifyBinaryIntArithInt64Lemmas.simplify_ok; eassumption.
Qed.

Theorem binary_int_arith_nativeint_correct : binary_int_arith_nativeint_correct_statement.
Proof.
  intros Hk1 Hk2 starts Rs Xs Nk HF HX HN HS HL HM HC HH HP HK op dacc term
    dbg arg1 arg1_ty arg2 arg2_ty x tenv arg1_m ty1_m arg2_m ty2_m Q d Hfits
    Hty1 Hty2 Hwf1 Hwf2 Hkd1 Hkd2 n s0 Hok0 Hstart Hheld.
  pose proof (SimplifyBinaryIntArithNativeintLemmas.L starts) as Ls.
  held_split Ls.
  eapply SimplifyBinaryIntArithNativeintLemmas.simplify_ok; eassumption.
Qed.
