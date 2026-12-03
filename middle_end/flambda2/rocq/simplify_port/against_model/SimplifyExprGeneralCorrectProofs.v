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

(* The proof of the statement of SimplifyExprGeneralCorrectSpec.v: the
   induction at the choice at every record [D] of clauses at a direct
   call. The proof is the one of [simplify_expr_correct] in
   SimplifyExprCorrectProofs.v, with the names of the choice at [D].

   This file follows no file of the compiler. *)

From SimplifyPort Require Import Port_monad Kit_laws.
From SimplifyPortAgainstModel Require Import SimplifyCodesSpec
  SimplifyCodesDecl SimplifyExprInductionProofs SimplifyExprCorrectSpec
  SimplifyExprGeneralChoiceSpec SimplifyExprGeneralCorrectSpec
  SimplifyExprCorrectProofs.

Theorem simplify_expr_correct_gen : simplify_expr_correct_gen_statement.
Proof.
  unfold simplify_expr_correct_gen_statement.
  intros D starts Rs Xs Ss Gs Us Ws Is Iu Ps PRp PRt good H1 H2 H3 H4 H5 H6
    H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 f.
  exact (simplify_expr_induction starts Rs Xs Ss
           (the_work_gen D (record_states starts) Rs Xs Ss Gs good) Us Ws Is
           good the_covered (the_uses_of Rs Xs) the_kept
           (the_reads_gen D (record_states starts) Rs Xs Ss Gs)
           (the_asks_gen D (record_states starts) Rs Xs Ss Gs good)
           (the_answers_of Rs Xs Us Ws Is Iu Ps good) the_answers_ok
           (the_asks_up_gen D (record_states starts) Rs Xs Ss Gs Us Ws Is Iu
              Ps PRp PRt good)
           (the_acc_ok Xs)
           the_covered_in_eight H1 H2 H3 H4 H5 H6 H7 H8
           H9 H10 H11 H12 H13 H14 H15 H16 f).
Qed.
