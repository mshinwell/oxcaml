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
   SimplifyLetContRecursiveCorrectSpec.v: the theorem of the case at
   the arms of the choice; the premises on [reads] and [asks] are the
   fixed point of the clauses unfolded ([gfp_unfold], with the
   monotonicity of the clauses, SimplifyExprCorrectProofs.v).

   This file follows no file of the compiler. *)

From SimplifyPort Require Import Port_monad Kit_laws.
From SimplifyPortAgainstModel Require Import SimplifyExprCorrectProofs
  SimplifyLetContRecursiveCorrectSpec.
From SimplifyPortAgainstModel Require SimplifyLetContRecursiveDownProofs.

Theorem simplify_let_cont_recursive_down_correct : simplify_let_cont_recursive_down_correct_statement.
Proof.
  unfold simplify_let_cont_recursive_down_correct_statement,
    correct_down_case.
  intros starts Rs Xs Ss Gs Us Ws Is Iu Ps PRp PRt good Hcf Htext Hcreate.
  apply (SimplifyLetContRecursiveDownProofs.let_cont_rec_down starts Rs Xs Ss
           (the_work (record_states starts) Rs Xs Gs good) Us Ws Is good
           the_covered (the_uses_of Rs Xs) the_kept
           (the_reads (record_states starts) Rs Xs Ss Gs)
           (the_asks (record_states starts) Rs Xs Ss Gs good)
           (the_answers_of Rs Xs Us Ws Is Iu Ps good) the_answers_ok
           (the_asks_up (record_states starts) Rs Xs Ss Gs Us Ws Is Iu Ps PRp
              PRt good)
           (the_acc_ok Xs) Hcf Htext Hcreate).
  - intros s expr e_m [hs [b Ee]] Hr. subst e_m.
    unfold the_reads in Hr.
    apply (gfp_unfold _ _ (reads_step_monotone _ Rs Xs Ss Gs)) in Hr.
    exact Hr.
  - intros s dacc tenv metadata_of expr handlers_m body_m Ha.
    unfold the_asks in Ha.
    apply (gfp_unfold _ _ (asks_step_monotone _ Rs Xs Ss Gs good)) in Ha.
    exact Ha.
Qed.
