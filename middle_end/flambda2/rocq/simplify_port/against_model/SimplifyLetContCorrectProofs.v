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

(* The proofs of the three statements of SimplifyLetContCorrectSpec.v.
   Each of the first two is the theorem of the case with the two
   forms at the arms of the choice; the premises on [reads], [asks]
   and [asks_up] are the fixed point of the clauses unfolded
   ([gfp_unfold], with the monotonicity of the clauses,
   SimplifyExprCorrectProofs.v), the premise on the data is the
   choice's definition, and the premise on [the_answers_ok] of the
   way up is [the_answers_ok_gives_kept]. The third is from the two
   landed theorems of the answers through a handler
   ([answers_through_fail_any], [answers_through_stable],
   [answers_through_avoid], FlambdaModelExitsProofs.v).

   This file follows no file of the compiler. *)

From SimplifyPort Require Import Port_monad Kit_laws.
From SimplifyPortAgainstModel Require Import SimplifyExprCorrectProofs
  SimplifyLetContCorrectSpec.
From SimplifyPortAgainstModel Require FlambdaModelExitsSpec
  FlambdaModelExitsProofs SimplifyLetContUpClausesSpec
  SimplifyLetContBothDownProofs SimplifyLetContKeptAnswersProofs
  SimplifyLetContBothUpProofs.

Theorem simplify_let_cont_down_correct : simplify_let_cont_down_correct_statement.
Proof.
  unfold simplify_let_cont_down_correct_statement, correct_down_case.
  intros starts Rs Xs Ss Gs Us Ws Is Iu good Hcf Hgood Htext Henter Hlift
    Htypes.
  apply (SimplifyLetContBothDownProofs.let_cont_both_down starts Rs Xs Ss
           (the_work (record_states starts) Rs Xs Gs good) Us Ws Is good
           the_covered (the_uses_of Rs Xs) the_kept
           (the_reads (record_states starts) Rs Xs Ss Gs)
           (the_asks (record_states starts) Rs Xs Ss Gs good)
           (the_answers_of Rs Xs Us Ws Is Iu good) the_answers_ok
           (the_asks_up (record_states starts) Rs Xs Ss Gs Us Ws Is Iu good)
           (the_acc_ok Xs) Hcf Hgood Htext Henter Hlift Htypes).
  - intros s expr e_m [k [h [b Ee]]] Hr. subst e_m.
    unfold the_reads in Hr.
    apply (gfp_unfold _ _ (reads_step_monotone _ Rs Xs Ss Gs)) in Hr.
    exact Hr.
  - intros s dacc tenv metadata_of expr k_m h_m body_m Ha.
    unfold the_asks in Ha.
    apply (gfp_unfold _ _ (asks_step_monotone _ Rs Xs Ss Gs good)) in Ha.
    exact Ha.
Qed.

Theorem simplify_let_cont_up_correct : simplify_let_cont_up_correct_statement.
Proof.
  unfold simplify_let_cont_up_correct_statement, correct_up_case.
  intros starts Rs Xs Ss Gs Us Ws Is Iu good HX Hel Htext.
  apply (SimplifyLetContBothUpProofs.let_cont_both_up starts Rs Xs Ss
           (the_work (record_states starts) Rs Xs Gs good) Us Ws Is good
           the_covered (the_uses_of Rs Xs) the_kept
           (the_reads (record_states starts) Rs Xs Ss Gs)
           (the_asks (record_states starts) Rs Xs Ss Gs good)
           (the_answers_of Rs Xs Us Ws Is Iu good) the_answers_ok
           (the_asks_up (record_states starts) Rs Xs Ss Gs Us Ws Is Iu good)
           (the_acc_ok Xs) HX Hel Htext
           SimplifyLetContKeptAnswersProofs.the_answers_ok_gives_kept).
  - intros s D_h D_b tenv k h body se Hd. exact Hd.
  - intros s uacc tenv se k_m h_m body_m Ha.
    unfold the_asks_up in Ha.
    apply (gfp_unfold _ _
             (asks_up_step_monotone _ Rs Xs Ss Gs Us Ws Is Iu good))
      in Ha.
    exact Ha.
Qed.

Theorem let_cont_answers_ok_inside : let_cont_answers_ok_inside_statement.
Proof.
  unfold let_cont_answers_ok_inside_statement.
  intros k params metadata handler body after [Hf [Hs Ha]] Hap Hcc Hkf.
  unfold SimplifyLetContUpClausesSpec.answers_inside.
  cbn [handler_params handler_metadata_of handler_term].
  split.
  - split; [ | split].
    + exact (FlambdaModelExitsProofs.answers_through_fail_any k params
               metadata handler after Hf).
    + intros l Hl.
      apply FlambdaModelExitsProofs.answers_through_stable.
      * exact (Hs l (Binds_handler k params metadata handler body l Hl)).
      * intros x Hx. exact (Hap l x (or_introl Hl) Hx).
    + intros k1 Hk1.
      apply FlambdaModelExitsProofs.answers_through_avoid.
      * exact (Ha k1
                 (Binds_cont_handler k params metadata handler body k1 Hk1)).
      * exact Hcc.
      * exact (Hkf k1 (or_introl Hk1)).
  - split; [ | split].
    + exact (FlambdaModelExitsProofs.answers_through_fail_any k params
               metadata handler after Hf).
    + intros l Hl.
      apply FlambdaModelExitsProofs.answers_through_stable.
      * exact (Hs l
                 (Binds_let_cont_body k
                    (FlambdaModel.Handler params metadata handler) body l
                    Hl)).
      * intros x Hx. exact (Hap l x (or_intror Hl) Hx).
    + intros k1 Hk1.
      apply FlambdaModelExitsProofs.answers_through_avoid.
      * exact (Ha k1
                 (Binds_cont_let_cont_body k
                    (FlambdaModel.Handler params metadata handler) body k1
                    Hk1)).
      * exact Hcc.
      * exact (Hkf k1 (or_intror Hk1)).
Qed.
