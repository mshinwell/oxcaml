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

(* The proof of the statement of
   SimplifyLetContRecursiveUpCorrectSpec.v: the theorem of the case
   at the arm of the choice; the premise on [asks_up] is the fixed
   point of the clauses unfolded ([gfp_unfold], with the monotonicity
   of the clauses, SimplifyExprCorrectProofs.v), and the premise on
   the data is the choice's definition.

   This file follows no file of the compiler. *)

From SimplifyPort Require Import Port_monad Kit_laws.
From SimplifyPortAgainstModel Require Import SimplifyExprCorrectProofs
  SimplifyLetContRecursiveUpCorrectSpec.
From SimplifyPortAgainstModel Require SimplifyLetContRecursiveUpProofs.

Theorem simplify_let_cont_recursive_up_correct : simplify_let_cont_recursive_up_correct_statement.
Proof.
  unfold simplify_let_cont_recursive_up_correct_statement, correct_up_case.
  intros starts Rs Xs Ss Gs Us Ws Is Iu Ps PRp PRt good HX Hel Htext Hmade.
  apply (SimplifyLetContRecursiveUpProofs.let_cont_rec_up starts Rs Xs Ss
           (the_work (record_states starts) Rs Xs Gs good) Us Ws Is good
           the_covered (the_uses_of Rs Xs) the_kept
           (the_reads (record_states starts) Rs Xs Ss Gs)
           (the_asks (record_states starts) Rs Xs Ss Gs good)
           (the_answers_of Rs Xs Us Ws Is Iu Ps good) the_answers_ok
           (the_asks_up (record_states starts) Rs Xs Ss Gs Us Ws Is Iu Ps PRp
              PRt good)
           (the_acc_ok Xs) HX Hel Htext Hmade).
  - intros s D_hs D_b tenv handlers body se Hd. exact Hd.
  - intros s uacc tenv se handlers_m body_m Ha.
    unfold the_asks_up in Ha.
    apply (gfp_unfold _ _
             (asks_up_step_monotone _ Rs Xs Ss Gs Us Ws Is Iu Ps PRp PRt
                good))
      in Ha.
    exact Ha.
Qed.
