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


(* The proof of the statement of SimplifyExprCorrectAtOneReadingSpec.v:
   the 16 case theorems at the one reading, and [simplify_expr_correct].
   This file follows no file of the compiler. *)

From SimplifyPort Require Import Port_monad Kit_laws.
From SimplifyPortAgainstModel Require Import
  SimplifyExprCorrectAtOneReadingSpec.
From SimplifyPortAgainstModel Require SimplifyStatesSpec
  SimplifyExprStateLawsSpec SimplifyInvalidCorrectSpec
  SimplifyExprCorrectProofs SimplifyLetCorrectProofs
  SimplifyLetContCorrectProofs SimplifyApplyCorrectProofs
  SimplifyApplyUpCorrectProofs SimplifyApplyContCorrectProofs
  SimplifyApplyContUpCorrectProofs SimplifySwitchCorrectProofs
  SimplifySwitchUpCorrectProofs SimplifyInvalidCorrectProofs
  SimplifyLetStaticCorrectProofs.
From SimplifyPortAgainstModel Require Import
  SimplifyLetContRecursiveCorrectProofs
  SimplifyLetContRecursiveUpCorrectProofs.

(* At a constant family, four fields of [readings_follow] compare a
   reading with itself (three equations and one equivalence); the fifth,
   [variable_type_held], is the hypothesis. *)
Lemma readings_follow_at_one_reading :
  forall (St : states) (R : readings),
    variable_type_held_at St R ->
    SimplifyStatesSpec.readings_follow St (fun _ => R).
Proof.
  intros St R Hheld. constructor; intros; try reflexivity; eauto.
Qed.

Theorem simplify_expr_correct_at_one_reading : simplify_expr_correct_at_one_reading_statement.
Proof.
  unfold simplify_expr_correct_at_one_reading_statement.
  intros starts R X S G U W I SU Iu Ps PRp PRt good name_of
    Htexts Hcmaps Happly_conts Hsimplified Haccumulator Hsimples Hlibrary
    Henvironments Hswitches Hlists Hup_texts Hup_terms Hswitches_up
    Hmerges_up Hrewrites Hkepts Hinline_texts Hinline_terms Hcreate_simple
    Hsimple_equal Hlists_extra Hextra_let_texts Happly_cont_up_texts
    Htext_simplify_switch Htext_rebuild_switch Hlet_texts Hlet_results
    Hlet_run Hlet_rebuild Hlet_up Hlet_static_up Heliminator Hlet_cont_text
    Hlet_cont_rec_text Hlet_cont_eliminators Hrebuild_let_cont_text
    Hhandler_made Hrecursive_answers Happly_kept Hcall_results Happly_up
    Hinvalid_up_texts Hvariable_type_held Happly_cont_parts_held
    Hinvalid_parts_held Hswitch_parts_held Hlet_parts_held
    Hrebuild_apply_cont_keeps Hswitch_text_keeps Hrebuild_switch_keeps
    Henter_flow_keeps Hlifting_fold_keeps Hlifting_types_keep
    Hgood_meet_valued Hgood_kept_by_meets Hgood_declares_typed_fresh
    Huse_good.
  assert (Hreading_follows :
            SimplifyExprStateLawsSpec.reading_follows (record_states starts)
              (fun _ => cont_of X)).
  { intros s s' a _ _. reflexivity. }
  assert (Huses_follow :
            SimplifyInvalidCorrectSpec.uses_follow (record_states starts)
              (fun _ => R) (fun _ => X)).
  { intros s s' dacc k uses _ _ _ Huses. exact Huses. }
  assert (Hup_reads_follow :
            SimplifyInvalidCorrectSpec.up_reads_follow (record_states starts)
              (fun _ => X) (fun _ => U)).
  { intros s s' uacc _ _ _. cbv beta.
    split; [reflexivity |]. split; [reflexivity |].
    split; [reflexivity |]. split; intros; assumption. }
  pose proof (readings_follow_at_one_reading _ _ Hvariable_type_held)
    as Hreadings_follow.
  assert (Hinvalid_up :
            correct_up_case starts (fun _ => R) (fun _ => X) (fun _ => S)
              (fun _ => G) (fun _ => U) (fun _ => W) (fun _ => I) Iu Ps PRp
              PRt good is_invalid).
  { eapply SimplifyInvalidCorrectProofs.simplify_invalid_up_correct; eauto. }
  apply SimplifyExprCorrectProofs.simplify_expr_correct.
  - eapply SimplifyLetCorrectProofs.simplify_let_down_correct; eauto.
  - eapply SimplifyLetContCorrectProofs.simplify_let_cont_down_correct;
      eauto.
  - eapply simplify_let_cont_recursive_down_correct; eauto.
  - eapply SimplifyApplyCorrectProofs.simplify_apply_down_correct; eauto.
  - eapply SimplifyApplyContCorrectProofs.simplify_apply_cont_down_correct;
      eauto.
  - eapply SimplifySwitchCorrectProofs.simplify_switch_down_correct; eauto.
  - eapply SimplifyInvalidCorrectProofs.simplify_invalid_down_correct; eauto.
  - eapply SimplifyLetStaticCorrectProofs.simplify_let_static_down_correct;
      eauto.
  - eapply SimplifyLetCorrectProofs.simplify_let_up_correct; eauto.
  - eapply SimplifyLetContCorrectProofs.simplify_let_cont_up_correct; eauto.
  - eapply simplify_let_cont_recursive_up_correct; eauto.
  - eapply SimplifyApplyUpCorrectProofs.simplify_apply_up_correct; eauto.
  - eapply SimplifyApplyContUpCorrectProofs.simplify_apply_cont_up_correct;
      eauto.
  - eapply SimplifySwitchUpCorrectProofs.simplify_switch_up_correct; eauto.
  - exact Hinvalid_up.
  - eapply SimplifyLetStaticCorrectProofs.simplify_let_static_up_correct;
      eauto.
Qed.
