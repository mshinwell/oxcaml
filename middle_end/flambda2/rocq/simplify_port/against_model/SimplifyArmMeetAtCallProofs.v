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


(* THE PROOFS OF THE STATEMENTS OF SimplifyArmMeetAtCallSpec.v.

   - [arm_meet_at_call]: the proof of [arm_meet_states]
     (SimplifyArmMeetCallsPortProofs.v) with ONE CHANGE: at a return of
     the call, what that proof takes from the two fields of
     [meet_claims] is taken from the two premises on the call
     ([meet_witness_calls], [meet_bottom_calls]). The steps after
     that are the same, with the same landed lemmas.
   - [arm_meet_at_call_gives_states]: the group gives the two
     premises ([meet_claims_give_calls],
     SimplifyMeetClaimsCallsPortProofs.v).

   No function of the compiler is transcribed in this file. *)

From Stdlib Require Import ZArith List Sorting Lia.
From OxCamlFlambda2 Require FlambdaModel FlambdaKindModel FlambdaValueSpec
  FlambdaSemanticsSpec.
From OxCamlFlambda2Types Require FlambdaTypeGrammar FlambdaTypingEnv
  FlambdaTypingEnvSpec FlambdaBindingTime.
From SimplifyPort Require Import Port_monad Kit_laws.
From SimplifyPort.decl Require Are_lifting_conts Continuation_use_kind
  Flambda_arity Flow.
From SimplifyPortAgainstModel Require Import FlambdaPortIntArithInvalidSpec
  FlambdaPortIntArithInvalidProofs SimplifyTactics SimplifyReadingsSpec
  SimplifyExprReadingsSpec SimplifyExprContractsSpec SimplifyApplyContSpec
  SimplifyApplyContProofs SimplifySwitchReadingsSpec
  SimplifySwitchContractsSpec.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaValueSpec FlambdaSemanticsSpec FlambdaClosuresSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaBindingTime FlambdaTypingEnv
  FlambdaTypingEnvSpec FlambdaTypingEnvKindedSpec FlambdaMeetSpec
  FlambdaSimplifySwitchProofs FlambdaMeetKeepsSpec.
From SimplifyPortAgainstModel Require Import FlambdaModelExitsSpec
  FlambdaModelSwitchArmSpec FlambdaModelSwitchArmProofs
  SimplifyTypingEnvContractsSpec SimplifySwitchSpec.
From SimplifyPortAgainstModel Require Import SimplifyApplyContProofs
  FlambdaModelExitsProofs.
From SimplifyPortAgainstModel Require Import SimplifySimpleProofs
  SimplifySwitchProofs SimplifyApplyContWithinProofs SimplifySwitchWithinSpec
  SimplifySwitchWithinProofs.
From SimplifyPortAgainstModel Require Import SimplifyCodesSpec
  SimplifyCodesDecl SimplifyStatesSpec SimplifyStatesProofs
  SimplifyEnvironmentsPortSpec SimplifyJoinEquationsStatesSpec
  SimplifyTermsCallsSpec SimplifyTermsCallsPortSpec SimplifyArmMeetCallsSpec
  SimplifyArmMeetCallsPortSpec SimplifyMeetClaimsCallsSpec
  SimplifyMeetClaimsCallsPortSpec SimplifyMeetClaimsCallsPortProofs
  SimplifyArmMeetAtCallSpec.
Import ListNotations.

Theorem arm_meet_at_call : arm_meet_at_call_statement.
Proof.
  intros St Rs good Hval Hkeep te ty sty s0 Hwc Hbc Hkc Htc.
  unfold later_ok, if_returns_okp. intros n s Hoks Hst Hheld.
  pose proof (Hwc n s Hoks Hst Hheld) as W1.
  pose proof (Hbc n s Hoks Hst Hheld) as W2.
  pose proof (Hkc n s Hoks Hst Hheld) as W3.
  pose proof (Htc n s Hoks Hst Hheld) as W4.
  unfold wp, ends in *.
  destruct (Port_monad.run (T.meet te ty sty) n s) as [r s' | e s' | ];
    [ | exact I | exact I].
  intros tenv s_m c_m ty_m d Hte Hfits Hnoext Hmem Hkind Htsit Hty Hsty.
  assert (Hasked :
            meet_asked (Rs s) te ty sty tenv ty_m (this_naked_immediate d)).
  { refine (conj Hte (conj Hty (conj Hsty _))).
    exact (switch_arm_meet_inputs tenv s_m c_m ty_m d Hfits Hmem Hkind
             Htsit). }
  destruct (type_simple_in_term_exn_answer tenv _ s_m c_m ty_m Htsit)
    as (k & nm & mm & _ & Ety & _).
  assert (Htags : forall valuation : env,
            type_tags_of_blocks valuation ty_m
            /\ type_tags_of_blocks valuation (this_naked_immediate d)).
  { intros valuation. split; apply no_tag_names_tags;
      [rewrite Ety; apply alias_tags_nil | reflexivity]. }
  assert (Heq1 : equation_names_with_kinds ty_m = [])
    by (rewrite Ety; destruct k as [| [] | |]; reflexivity).
  assert (Heq2 : equation_names_with_kinds (this_naked_immediate d) = [])
    by reflexivity.
  assert (Hone : one_constant ty_m \/ one_constant (this_naked_immediate d))
    by (right; eexists; reflexivity).
  specialize (W1 tenv ty_m (this_naked_immediate d)).
  specialize (W2 tenv ty_m (this_naked_immediate d)).
  destruct r as [[ty' env_d] | ].
  - destruct (W1 Hasked ty' env_d eq_refl) as (tenv' & t & Henv' & Ht & Hok).
    pose proof
      (W4 tenv ty_m (this_naked_immediate d) Hasked ty' env_d tenv' t eq_refl
         Henv' Ht) as Hmem'.
    destruct
      (W3 tenv ty_m (this_naked_immediate d) Hasked ty' env_d tenv' t eq_refl
         Henv' Ht Hnoext Heq1 Heq2 Hone) as (Hkenv & _ & _).
    exists tenv'. split; [exact Henv' | ].
    split; [ | split; [exact Hmem' | split; [exact (proj1 Hkenv) | ]]];
      [ | exact Hkenv].
    intros outers Hknown statics vars valuation Hstart0 Heval.
    pose proof Hstart0 as (Hb & Hsat & Hag & Hg0).
    pose proof (proj1 (proj1 (within_all_parts good outers tenv statics
                                valuation) Hg0)) as Hg.
    assert (Hstart : starts good tenv statics vars valuation)
      by exact (conj Hb (conj Hsat (conj Hag Hg))).
    destruct (Hval _ _ _ Hg) as (Hv & Htb).
    destruct (switch_arm_value good tenv s_m c_m ty_m statics vars valuation
                d Hmem Htsit Hstart Heval) as (H1 & H2).
    destruct (Hok statics valuation _
                (conj Hv (conj Hsat (conj Htb (Htags valuation)))) H1 H2)
      as (valuation' & Hext & Hsat' & _ & Htb' & _).
    assert (Hscope : forall x : variable,
              in_scope_in_terms tenv' x -> in_scope_in_terms tenv x).
    { intros x Hx. unfold in_scope_in_terms in *.
      specialize (Hmem' (Var x)). unfold Typing_env.mem_simple in Hmem'.
      rewrite <- Hmem'. exact Hx. }
    exists valuation'.
    split; [intros x Hx; exact (Hb x (Hscope x Hx)) | ].
    split; [exact Hsat' | ].
    split.
    + intros x Hx. pose proof (Hscope x Hx) as Hx0.
      rewrite (Hext x (mem_normal_none_var tenv x Hx0)).
      exact (Hag x Hx0).
    + exact (within_all_extended good good outers tenv tenv' statics
               valuation valuation' Hknown Hext Hg0
               (Hkeep tenv tenv' statics valuation valuation' Hkenv Hmem' Hext
                  Hsat' Htb' Hg)).
  - intros statics vars valuation Hstart Heval.
    pose proof Hstart as (Hb & Hsat & Hag & Hg).
    destruct (Hval _ _ _ Hg) as (Hv & Htb).
    destruct (switch_arm_value good tenv s_m c_m ty_m statics vars valuation
                d Hmem Htsit Hstart Heval) as (H1 & H2).
    exact (W2 Hasked eq_refl statics valuation _
             (conj Hv (conj Hsat (conj Htb (Htags valuation))))
             (conj H1 H2)).
Qed.

Theorem arm_meet_at_call_gives_states : arm_meet_at_call_gives_states_statement.
Proof.
  intros H St Rs good HM Hval Hkeep te ty sty s0 Hkc Htc.
  destruct (meet_claims_give_calls St Rs HM te ty sty s0) as (Hw & Hb).
  exact (H St Rs good Hval Hkeep te ty sty s0 Hw Hb Hkc Htc).
Qed.

Print Assumptions arm_meet_at_call.
Print Assumptions arm_meet_at_call_gives_states.
