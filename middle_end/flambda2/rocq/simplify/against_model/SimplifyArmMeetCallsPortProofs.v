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


(* THE PROOFS OF THE STATEMENTS OF SimplifyArmMeetCallsPortSpec.v.

   - [port_meet_kept_calls_iff]: the instance of the form over a
     machine is the premise in the form of the states, by the law of
     SimplifyStatesProofs.v that says so of [later_ok]; the proof
     repeats that of [port_meet_terms_calls_iff]
     (SimplifyTermsCallsPortProofs.v).
   - [meet_keeps_gives_kept_calls]: at a return of the call, the
     landed premise is used at the readings given; the four
     conditions of the new premise are not used.
   - [arm_meet_states]: the forms are opened ([later_ok], [wp]) and
     the cases of the run of the call are taken. At a return, the two
     fields of [meet_claims] and the two premises on the call are
     used at the state of the call and at the readings given. What is
     left repeats the steps of the proof of the landed [arm_meet_w]
     (SimplifySwitchWithinProofs.v), with the same landed lemmas.
   - [environments_give_arm_meet_calls],
     [environments_give_meet_claims]: the fields of the group
     [environments] are used at the reading of the group, which is
     the reading of each state.
   [wp_all] and [wp_premise_in0] are two laws of [wp] that the proofs
   use: a property of each [x], and a property under a premise.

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
  SimplifyArmMeetCallsPortSpec.
Import ListNotations.

Lemma wp_all {A X : Type} (m : M A) (Q : X -> A -> ocaml_state -> Prop)
    (n : nat) (s : ocaml_state) :
  (forall x : X, wp m (Q x) any_exn n s) ->
  wp m (fun a s' => forall x : X, Q x a s') any_exn n s.
Proof.
  unfold wp, ends.
  destruct (Port_monad.run m n s) as [a s' | e s' | ];
    [intros H x; exact (H x) | intros _; exact I | intros _; exact I].
Qed.

Lemma wp_premise_in0 {A : Type} (m : M A) (P : Prop)
    (Q : A -> ocaml_state -> Prop) (n : nat) (s : ocaml_state) :
  (P -> wp m Q any_exn n s) -> wp m (fun a s' => P -> Q a s') any_exn n s.
Proof.
  unfold wp, ends.
  destruct (Port_monad.run m n s) as [a s' | e s' | ];
    [intros H Hp; exact (H Hp) | intros _; exact I | intros _; exact I].
Qed.

Theorem port_meet_kept_calls_iff : port_meet_kept_calls_iff_statement.
Proof.
  intros St Rs te ty1 ty2 s0. apply iff_sym.
  pose (cx := dcode_of (T.Typing_env.t * T.t * T.t)).
  exact
    (port_later_ok_iff St s0 cx _ (te, ty1, ty2) _ _ _
       (fun _ _ _ => iff_refl _)).
Qed.

Theorem meet_keeps_gives_kept_calls : meet_keeps_gives_kept_calls_statement.
Proof.
  intros St Rs te ty1 ty2 s0 H.
  unfold meet_kept_calls, meet_keeps_calls, later_ok, if_returns_okp in *.
  intros n s Hok Hst Hheld.
  eapply wp_weaken; [exact (H n s Hok Hst Hheld) | | intros e s' _; exact I].
  intros answer s' Hk tenv t1 t2 (Hte & Ht1 & _ & _) ty te' tenv' t Ea Henv Ht
    _ _ _ _.
  exact (Hk ty te' tenv tenv' t1 t Ea Hte Henv Ht1 Ht).
Qed.

Theorem arm_meet_states : arm_meet_states_statement.
Proof.
  intros St Rs good HM Hval Hkeep te ty sty s0 Hkc Htc.
  unfold later_ok, if_returns_okp. intros n s Hoks Hst Hheld.
  pose proof
    (fun tenv t1 t2 =>
       meet_witness_ok St Rs HM te ty sty tenv t1 t2 n s Hoks Hheld) as W1.
  pose proof
    (fun tenv t1 t2 =>
       meet_bottom_ok St Rs HM te ty sty tenv t1 t2 n s Hoks Hheld) as W2.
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

Theorem environments_give_arm_meet_calls : environments_give_arm_meet_calls_statement.
Proof.
  intros R name_of subkind_of E St Rs HR te ty1 ty2 s0.
  split.
  - unfold meet_kept_calls, later_ok, if_returns_okp.
    intros n s _ _ _.
    apply wp_all. intros tenv. apply wp_all. intros t1. apply wp_all.
    intros t2. apply wp_premise_in0. intros Hasked.
    rewrite HR in Hasked.
    eapply wp_weaken;
      [exact (meet_kept R name_of subkind_of E te ty1 ty2 tenv t1 t2 Hasked
                n s)
      | | intros e s' _; exact I].
    intros answer s' Hk ty te' tenv' t Ea Henv Ht.
    rewrite HR in Henv, Ht. exact (Hk ty te' tenv' t Ea Henv Ht).
  - unfold meet_terms_calls, later_ok, if_returns_okp.
    intros n s _ _ _.
    apply wp_all. intros tenv. apply wp_all. intros t1. apply wp_all.
    intros t2. apply wp_premise_in0. intros Hasked.
    rewrite HR in Hasked.
    eapply wp_weaken;
      [exact (meet_terms R name_of subkind_of E te ty1 ty2 tenv t1 t2 Hasked
                n s)
      | | intros e s' _; exact I].
    intros answer s' Hk ty te' tenv' t Ea Henv Ht.
    rewrite HR in Henv, Ht. exact (Hk ty te' tenv' t Ea Henv Ht).
Qed.

Theorem environments_give_meet_claims : environments_give_meet_claims_statement.
Proof.
  intros R name_of subkind_of E St Rs HR.
  split.
  - intros te ty1 ty2 tenv t1 t2 n s _ _.
    apply wp_premise_in0. intros Hasked. rewrite HR in Hasked.
    eapply wp_weaken;
      [exact
         (wp_and _ _ _ n s
            (meet_answer_reads R name_of subkind_of E te ty1 ty2 tenv t1 t2
               Hasked n s)
            (meet_ok R name_of subkind_of E te ty1 ty2 tenv t1 t2 Hasked n s))
      | | intros e s' _; exact I].
    intros answer s' (Hreads & Hok) ty te' Ea.
    destruct (Hreads ty te' Ea) as ((t & Ht) & (tenv' & Henv')).
    exists tenv', t. rewrite HR.
    split; [exact Henv' | ]. split; [exact Ht | ].
    exact (Hok ty te' tenv' t Ea Henv' Ht).
  - intros te ty1 ty2 tenv t1 t2 n s _ _.
    apply wp_premise_in0. intros Hasked. rewrite HR in Hasked.
    exact (meet_bottom R name_of subkind_of E te ty1 ty2 tenv t1 t2 Hasked
             n s).
Qed.

Print Assumptions port_meet_kept_calls_iff.
Print Assumptions meet_keeps_gives_kept_calls.
Print Assumptions arm_meet_states.
Print Assumptions environments_give_arm_meet_calls.
Print Assumptions environments_give_meet_claims.
