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

(* The proofs of SimplifyStringLengthStatesSpec.v. EACH IS A WALK OF THE
   ACTUAL RUN of [simplify_string_length], step by step, each call by
   its keeper (a call of the list: SimplifyStringLengthListedLemmas.v and
   the files that it names).
   - 157 and 100 KEEP THEIR NEST (the premise in the tree on the prover): its
     two levels give [DA.typing_env] and the answer [Need_meet] of
     [T.meet_strings], each at the state where the call before ended.
   - 140 and 120 HAVE NO NEST: the answer of the actual run is taken
     apart. [Known_result]: the set held at the prover's POST by
     [known_set_held] (the registered inverse of [Known_result]); then
     [String_info.Set_.is_empty]: where it answers true,
     [SPR.create_invalid] (invalid_not_shown, by [im_make_invalid]);
     else [DA.denv], [DE.machine_width], the string fold,
     [T.these_naked_immediates], [DA.add_variable] and [SPR.create]
     (computed_type_not_read, by [rm_make_result] and [made_computed]).
     [Need_meet]: as 157 (140) or as 100 (120), at the states of this
     run. [Invalid]: [SPR.create_invalid].
   - The type added in the branch of [Need_meet] is read by the claims
     [uac_unknown] (157, 140) or [nb_type_unknown] and the theorem of the
     binding (100, 120), at the unknown type of [K.naked_immediate],
     which is the kind in the tree by the field [naked_immediate_kind].

   The numbers of rows are those of a list of statements about Simplify
   which this tree has not; a number with no name beside it names
   nothing in this tree. THE STATEMENTS IN THE TREE of the numbers of this
   file that this file does not name: 100 [string_length_binds], 120
   [string_length_cases] (SimplifyUnaryBindsProofs.v); 140
   [string_length_correct], 157 [string_length_unknown]
   (SimplifyUnaryKindsProofs.v).

   This file follows no file of the compiler. *)

From Stdlib Require Import ZArith List.
From Simplify Require Import Port_monad Kit_laws.
Require Simplify.Simplify_unary_primitive.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaSemanticsSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar FlambdaTypingEnv.
From OxCamlFlambda2Types Require FlambdaTypeCreatorsProofs
  FlambdaSimplifyPassSpec.
From SimplifyAgainstModel Require Import SimplifyMachineSpec
  SimplifyCodesSpec SimplifyCodesDecl SimplifyStatesSpec SimplifyStatesProofs
  SimplifyReachedSpec SimplifyReachedProofs SimplifyDeclCallsSpec
  SimplifyTextCallsSpec SimplifyListTactics SimplifyStateLawsSpec
  SimplifyHeldLawsSpec SimplifyHeldLawsProofs
  SimplifyHeldLawsRecordSpec SimplifyHeldLawsRecordProofs
  SimplifyStateLawsMachineProofs SimplifyValueTextsStatesProofs
  SimplifyNameKindStatesProofs SimplifyDefinitionsStatesProofs
  SimplifyEquationClaimsPortProofs SimplifyBindingStatesProofs
  SimplifyUnaryGroupsStatesProofs SimplifyUnaryArithBindsStatesProofs
  SimplifyUnaryArithKnownStatesProofs SimplifyUnaryArithInvalidStatesProofs
  SimplifyUnaryArithBindsFullStatesProofs
  SimplifyUnaryArithSplitStatesProofs
  SimplifyStringLengthStatesSpec SimplifyStringLengthListedLemmas.
From SimplifyAgainstModel Require SimplifyUnaryKindsProofs
  SimplifyOutcomeSpec.
Import ListNotations.

(* ======================================================================== *)
(* 1. What a result says                                                    *)
(* ======================================================================== *)

(* The kind in the tree is the model's kind of [K.naked_immediate]. *)
Lemma string_kind :
  naked_immediate_kind ->
  kind_of_compiler K.naked_immediate
  = SimplifyUnaryBindsSpec.unary_kind string_u.
Proof. intros Hk. unfold naked_immediate_kind in Hk. rewrite Hk.
  reflexivity. Qed.

(* A RESULT OF THE TERM, whose accumulator has for [x] a type whose
   reading is the unknown type of [K.naked_immediate]: the right
   decision. *)
Lemma readback_correct_string (R : readings) (term : Named.t)
    (x : Bound_var.t) (tenv : Typing_env.t) (arg_m : simple) (r : SPR.t)
    (dacc' : DA.t) (ty : T.t) :
  naked_immediate_kind ->
  term_is_prim term ->
  port_result_is r term dacc' ->
  type_of_variable R dacc' x = Some ty ->
  type_reads R ty
    (FlambdaTypeGrammar.unknown (kind_of_compiler K.naked_immediate)) ->
  SimplifyUnaryPrimitivesSpec.result_correct R term x tenv
    (SimplifyUnaryKindsSpec.unary_term string_u arg_m) r.
Proof.
  intros Hk (prim & dbg & ->) Hr Hv Hty.
  rewrite (string_kind Hk) in Hty.
  destruct r as [simplified | f]; [ | contradiction].
  destruct Hr as [Hdacc Hnamed].
  destruct (SPR.simplified_named simplified) as [sn | ] eqn:Hsn;
    [ | contradiction].
  cbn [is_the_term] in Hnamed.
  exists
    (SimplifyOutcomeSpec.Decides
       (FlambdaSimplifyPassSpec.Stays_with_type
          (FlambdaTypeGrammar.unknown
             (SimplifyUnaryBindsSpec.unary_kind string_u)))).
  split.
  - unfold result_reads. rewrite Hsn. cbv beta iota. rewrite Hnamed, Hdacc.
    exists ty,
      (FlambdaTypeGrammar.unknown (SimplifyUnaryBindsSpec.unary_kind string_u)).
    split; [exact Hv | split; [exact Hty | left; split; reflexivity]].
  - exact
      (SimplifyUnaryKindsProofs.unknown_kind_correct tenv
         (FlambdaPrimitiveModel.Unary string_u) [arg_m]).
Qed.

(* ======================================================================== *)
(* 2. The four rows                                                         *)
(* ======================================================================== *)

(* Row 157. *)
Theorem string_length_unknown_states : string_length_unknown_states_statement.
Proof.
  intros starts Rs Xs HL HC Hk dacc term arg arg_ty x tenv arg_m d Hprim n
    s0 Hok0 Hstart Hheld.
  destruct Hstart as (Henv & Hbot & Hnone & Hnest).
  pose proof (Lr starts) as L.
  held_split L.
  unfold need_meet_answered_calls in Hnest.
  unfold U.simplify_string_length.
  walk L (keeps_da_typing_env starts dacc) with Hnest as te s1 Hte.
  walk L (keeps_meet_strings starts te arg_ty) with Hte as answer s2 Ha.
  subst answer. cbv beta iota.
  pose proof (held_naked_immediate starts s2 ltac:(assumption)) as Hkh.
  assert (Hacc2 : env_reads (Rs s2) (accumulator_typing_env (Xs s2) dacc)
                    tenv)
    by (apply Henv; [assumption | stays_chain L | held_solve L]).
  assert (Hnone2 : type_of_variable (Rs s2) dacc x = None).
  { rewrite (ual_variable_follows _ _ HL s0 s2 dacc x ltac:(stays_chain L)
               ltac:(held_solve L)).
    exact Hnone. }
  eapply (wp_end _ _ _ _ _ _ _
            (keeps_create_unknown starts dacc x K.naked_immediate term));
    [ walk_side L | walk_side L
    | eapply (uac_unknown _ _ _ HC dacc tenv x K.naked_immediate term);
      walk_side L | ].
  intros r s3 Hc _ _ _ _. cbv beta in Hc.
  destruct (Hc Hacc2 Hbot Hnone2) as (dacc' & ty & Hr & Hv & Hty).
  exact (readback_correct_string (Rs s3) term x tenv arg_m r dacc' ty Hk
           Hprim Hr Hv Hty).
Qed.

(* Row 140. *)
Theorem string_length_correct_states : string_length_correct_states_statement.
Proof.
  intros starts Rs Xs HL HC HI HR Hk dacc term arg arg_ty x tenv arg_m d
    Hprim n s0 Hok0 Hstart Hheld.
  destruct Hstart as (Henv & Hbot & Hnone).
  pose proof (Lr starts) as L.
  held_split L.
  unfold U.simplify_string_length.
  walk L (keeps_da_typing_env starts dacc) as te s1.
  walk L (keeps_meet_strings starts te arg_ty) as answer s2.
  destruct answer as [str_infos | | ]; cbv beta iota.
  - (* Known_result. *)
    match goal with
    | H : held _ s2 (T.Known_result str_infos) |- _ =>
        pose proof (known_set_held starts (dcode_of String_info.Set_.t) s2
                      str_infos ltac:(assumption) H) as Hstrs
    end.
    walk L (keeps_strings_is_empty starts str_infos) as b s3.
    destruct b; cbv iota.
    + walk_end L (keeps_create_invalid starts dacc)
        with (im_make_invalid _ HI dacc) as r s4 Hr.
      right; right. exact Hr.
    + walk_assoc.
      walk L (keeps_da_denv starts dacc) as denv s4.
      walk L (keeps_machine_width starts denv) as mw s5.
      walk L (keeps_string_fold starts mw str_infos) as lengths s6.
      walk L (keeps_these_naked_immediates starts lengths) as ty s7.
      walk L (keeps_add_variable starts dacc x ty) as dacc' s8.
      walk_end L (keeps_create starts term true dacc')
        with (rm_make_result _ HR term true dacc') as r s9 Hr.
      right; left. exact (made_computed term r dacc' Hprim Hr).
  - pose proof (held_naked_immediate starts s2 ltac:(assumption)) as Hkh.
    assert (Hacc2 : env_reads (Rs s2) (accumulator_typing_env (Xs s2) dacc)
                      tenv)
      by (apply Henv; [assumption | stays_chain L | held_solve L]).
    assert (Hnone2 : type_of_variable (Rs s2) dacc x = None).
    { rewrite (ual_variable_follows _ _ HL s0 s2 dacc x ltac:(stays_chain L)
                 ltac:(held_solve L)).
      exact Hnone. }
    eapply (wp_end _ _ _ _ _ _ _
              (keeps_create_unknown starts dacc x K.naked_immediate term));
      [ walk_side L | walk_side L
      | eapply (uac_unknown _ _ _ HC dacc tenv x K.naked_immediate term);
        walk_side L | ].
    intros r s3 Hc _ _ _ _. cbv beta in Hc.
    destruct (Hc Hacc2 Hbot Hnone2) as (dacc' & ty & Hr & Hv & Hty).
    left. exact (readback_correct_string (Rs s3) term x tenv arg_m r dacc' ty
                   Hk Hprim Hr Hv Hty).
  - walk_end L (keeps_create_invalid starts dacc)
      with (im_make_invalid _ HI dacc) as r s3 Hr.
    right; right. exact Hr.
Qed.

(* Row 100. *)
Theorem string_length_binds_states : string_length_binds_states_statement.
Proof.
  intros starts Rs Xs Dn tnm nmr Vs kind_of HL HHa HHe HVs HTs HNK HD HE
    HNB Hk dacc term arg arg_ty x good good' tenv x_m arg_m d Hm n s0 Hok0
    Hstart Hheld.
  destruct Hstart as (Henv & Hterm & Hx & Hnest).
  pose proof Hm as Hm'.
  destruct Hm'
    as (Hwf & Hfresh & Hfits & Htyfits & Hfv & Hruns & Hgv & Htags & Hgk).
  pose proof (Lr starts) as L.
  held_split L.
  unfold need_meet_answered_calls in Hnest.
  unfold U.simplify_string_length.
  walk L (keeps_da_typing_env starts dacc) with Hnest as te s1 Hte.
  walk L (keeps_meet_strings starts te arg_ty) with Hte as answer s2 Ha.
  subst answer. cbv beta iota.
  pose proof (held_naked_immediate starts s2 ltac:(assumption)) as Hkh.
  pose (K_m := SimplifyUnaryBindsSpec.unary_kind string_u).
  pose (Q := fun (sq : ocaml_state) (dacc' : DA.t) (s' : ocaml_state) =>
               stays (record_states starts) s0 sq ->
               exists tenv' : Typing_env.t,
                 env_reads (Rs s') (accumulator_typing_env (Xs s') dacc')
                   tenv'
                 /\ let_starts good good' tenv x_m K_m d tenv').
  assert (HQ :
            if_returns_ok (record_states starts)
              (dacc, x, K.naked_immediate, term)
              (port_unknown_then_add dacc x K.naked_immediate) Q).
  { intros nq sq Hokq Hhq. unfold Q. apply wp_under. intros Hstq.
    held_split L.
    unfold port_unknown_then_add.
    walk L (keeps_unknown starts K.naked_immediate)
      with (nb_type_unknown _ _ HNB K.naked_immediate) as ty s5 Hty.
    rewrite (string_kind Hk) in Hty.
    assert (Hb :
              wp (DA.add_variable dacc x ty)
                (fun dacc' s' =>
                   exists tenv' : Typing_env.t,
                     env_reads (Rs s')
                       (accumulator_typing_env (Xs s') dacc') tenv'
                     /\ let_starts good good' tenv x_m
                          (FlambdaTypeGrammar.kind
                             (FlambdaTypeGrammar.unknown K_m)) d tenv')
                any_exn nq s5).
    { apply (add_variable_starts_states starts Rs Xs Dn tnm nmr Vs kind_of
               HL HHa HHe HVs HTs HNK HD HE good good' dacc x ty tenv x_m
               (FlambdaTypeGrammar.unknown K_m) d Hwf Hfresh Hfits Htyfits
               Hfv Hruns Hgv Htags Hgk nq s5).
      - assumption.
      - split; [apply Henv; [assumption | stays_chain L | held_solve L] | ].
        split; [exact Hty | ].
        split.
        + exact (later_ok_later _ s0 s5 (dcode_of Bound_var.t) _ x _ _ L
                   ltac:(stays_chain L) (proj1 Hx)).
        + exact (later_ok_later _ s0 s5 (dcode_of Bound_var.t) _ x _ _ L
                   ltac:(stays_chain L) (proj2 Hx)).
      - held_solve L. }
    apply (wp_weaken _ _ _ _ _ _ _ Hb); [ | intros; exact I].
    intros dacc' s' (tenv' & Hr' & Hls).
    rewrite (FlambdaTypeCreatorsProofs.kind_unknown K_m) in Hls.
    exists tenv'. exact (conj Hr' Hls). }
  eapply (wp_end _ _ _ _ _ _ _
            (keeps_create_unknown starts dacc x K.naked_immediate term));
    [ walk_side L | walk_side L
    | apply (if_returns_ok_and _ _ _ _ _
               (nb_create_unknown_adds _ _ HNB dacc x K.naked_immediate term
                  Q HQ)
               (nb_flag _ _ HNB dacc x K.naked_immediate term));
      walk_side L | ].
  intros r s4 Hc Hok4 Hh4 Hg4 Hst4. cbv beta in Hc.
  destruct Hc as ((dacc' & Hr & HQ4) & Hflag).
  destruct (HQ4 ltac:(stays_chain L)) as (tenv' & Hr' & Hls).
  assert (Hterm4 : term_reads_as (Rs s4) term d)
    by (apply Hterm; [assumption | stays_chain L | held_solve L]).
  unfold port_result_is in Hr. unfold result_flag_is in Hflag.
  unfold result_binds_states, SimplifyResultBindsSpec.does_not_reify.
  destruct r as [simplified | rw]; [ | destruct Hr].
  destruct Hr as (Hdacc & Hsn).
  destruct (SPR.simplified_named simplified) as [sn | ];
    [ | destruct Hsn].
  split; [ | exact Hflag].
  exists d, tenv'.
  split; [exact (Hterm4 _ Hsn) | ].
  split; [intros statics hp hp' rd rd' vars v _ Hrun; exact Hrun | ].
  rewrite Hdacc. exact (conj Hr' Hls).
Qed.

(* Row 120. *)
Theorem string_length_cases_states : string_length_cases_states_statement.
Proof.
  intros starts Rs Xs Dn tnm nmr Vs kind_of HL HHa HHe HVs HTs HNK HD HE
    HNB HI HR Hk dacc term arg arg_ty x good good' tenv x_m arg_m d Hprim Hm
    n s0 Hok0 Hstart Hheld.
  destruct Hstart as (Henv & Hterm & Hx).
  pose proof Hm as Hm'.
  destruct Hm'
    as (Hwf & Hfresh & Hfits & Htyfits & Hfv & Hruns & Hgv & Htags & Hgk).
  pose proof (Lr starts) as L.
  held_split L.
  unfold U.simplify_string_length.
  walk L (keeps_da_typing_env starts dacc) as te s1.
  walk L (keeps_meet_strings starts te arg_ty) as answer s2.
  destruct answer as [str_infos | | ]; cbv beta iota.
  - (* Known_result. *)
    match goal with
    | H : held _ s2 (T.Known_result str_infos) |- _ =>
        pose proof (known_set_held starts (dcode_of String_info.Set_.t) s2
                      str_infos ltac:(assumption) H) as Hstrs
    end.
    walk L (keeps_strings_is_empty starts str_infos) as b s3.
    destruct b; cbv iota.
    + walk_end L (keeps_create_invalid starts dacc)
        with (im_make_invalid _ HI dacc) as r s4 Hr.
      right; right. exact Hr.
    + walk_assoc.
      walk L (keeps_da_denv starts dacc) as denv s4.
      walk L (keeps_machine_width starts denv) as mw s5.
      walk L (keeps_string_fold starts mw str_infos) as lengths s6.
      walk L (keeps_these_naked_immediates starts lengths) as ty s7.
      walk L (keeps_add_variable starts dacc x ty) as dacc' s8.
      walk_end L (keeps_create starts term true dacc')
        with (rm_make_result _ HR term true dacc') as r s9 Hr.
      right; left. exact (made_computed term r dacc' Hprim Hr).
  - pose proof (held_naked_immediate starts s2 ltac:(assumption)) as Hkh.
    pose (K_m := SimplifyUnaryBindsSpec.unary_kind string_u).
    pose (Q := fun (sq : ocaml_state) (dacc' : DA.t) (s' : ocaml_state) =>
                 stays (record_states starts) s0 sq ->
                 exists tenv' : Typing_env.t,
                   env_reads (Rs s') (accumulator_typing_env (Xs s') dacc')
                     tenv'
                   /\ let_starts good good' tenv x_m K_m d tenv').
    assert (HQ :
              if_returns_ok (record_states starts)
                (dacc, x, K.naked_immediate, term)
                (port_unknown_then_add dacc x K.naked_immediate) Q).
    { intros nq sq Hokq Hhq. unfold Q. apply wp_under. intros Hstq.
      held_split L.
      unfold port_unknown_then_add.
      walk L (keeps_unknown starts K.naked_immediate)
        with (nb_type_unknown _ _ HNB K.naked_immediate) as ty s5 Hty.
      rewrite (string_kind Hk) in Hty.
      assert (Hb :
                wp (DA.add_variable dacc x ty)
                  (fun dacc' s' =>
                     exists tenv' : Typing_env.t,
                       env_reads (Rs s')
                         (accumulator_typing_env (Xs s') dacc') tenv'
                       /\ let_starts good good' tenv x_m
                            (FlambdaTypeGrammar.kind
                               (FlambdaTypeGrammar.unknown K_m)) d tenv')
                  any_exn nq s5).
      { apply (add_variable_starts_states starts Rs Xs Dn tnm nmr Vs kind_of
                 HL HHa HHe HVs HTs HNK HD HE good good' dacc x ty tenv x_m
                 (FlambdaTypeGrammar.unknown K_m) d Hwf Hfresh Hfits Htyfits
                 Hfv Hruns Hgv Htags Hgk nq s5).
        - assumption.
        - split; [apply Henv; [assumption | stays_chain L | held_solve L] | ].
          split; [exact Hty | ].
          split.
          + exact (later_ok_later _ s0 s5 (dcode_of Bound_var.t) _ x _ _ L
                     ltac:(stays_chain L) (proj1 Hx)).
          + exact (later_ok_later _ s0 s5 (dcode_of Bound_var.t) _ x _ _ L
                     ltac:(stays_chain L) (proj2 Hx)).
        - held_solve L. }
      apply (wp_weaken _ _ _ _ _ _ _ Hb); [ | intros; exact I].
      intros dacc' s' (tenv' & Hr' & Hls).
      rewrite (FlambdaTypeCreatorsProofs.kind_unknown K_m) in Hls.
      exists tenv'. exact (conj Hr' Hls). }
    eapply (wp_end _ _ _ _ _ _ _
              (keeps_create_unknown starts dacc x K.naked_immediate term));
      [ walk_side L | walk_side L
      | apply (if_returns_ok_and _ _ _ _ _
                 (nb_create_unknown_adds _ _ HNB dacc x K.naked_immediate term
                    Q HQ)
                 (nb_flag _ _ HNB dacc x K.naked_immediate term));
        walk_side L | ].
    intros r s4 Hc Hok4 Hh4 Hg4 Hst4. cbv beta in Hc.
    destruct Hc as ((dacc' & Hr & HQ4) & Hflag).
    destruct (HQ4 ltac:(stays_chain L)) as (tenv' & Hr' & Hls).
    assert (Hterm4 : term_reads_as (Rs s4) term d)
      by (apply Hterm; [assumption | stays_chain L | held_solve L]).
    left.
    unfold port_result_is in Hr. unfold result_flag_is in Hflag.
    unfold result_binds_states, SimplifyResultBindsSpec.does_not_reify.
    destruct r as [simplified | rw]; [ | destruct Hr].
    destruct Hr as (Hdacc & Hsn).
    destruct (SPR.simplified_named simplified) as [sn | ];
      [ | destruct Hsn].
    split; [ | exact Hflag].
    exists d, tenv'.
    split; [exact (Hterm4 _ Hsn) | ].
    split; [intros statics hp hp' rd rd' vars v _ Hrun; exact Hrun | ].
    rewrite Hdacc. exact (conj Hr' Hls).
  - walk_end L (keeps_create_invalid starts dacc)
      with (im_make_invalid _ HI dacc) as r s3 Hr.
    right; right. exact Hr.
Qed.
