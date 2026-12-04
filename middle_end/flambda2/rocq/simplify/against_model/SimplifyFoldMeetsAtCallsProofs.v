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


(* THE PROOFS OF THE STATEMENTS OF SimplifyFoldMeetsAtCallsSpec.v.

   - [fold_meets_at_calls]: the proof of [fold_meets_states]
     (SimplifyFoldMeetsStatesProofs.v) with ONE CHANGE, made in the
     step ([fold_meet_step_wp_calls]): what that proof takes from
     the fields [subkind_type_witness_ok], [meet_witness_ok] and
     [meet_alias_left_ok] of the three groups is taken from the
     three premises of the nest, each at the state of its call. The
     lemma of the inner function ([fold_meets_aux_calls]) carries
     the nest beside [fold_meets_calls]. The other steps and the
     landed lemmas are the same; the small laws of
     SimplifyFoldMeetsStatesProofs.v are used by their names.
   - [claims_give_fold_meets_claims_calls]: by induction on the
     list of the types; at each call the groups give the premises
     ([subkind_claims_give_calls],
     [meet_kept_claims_give_alias_left_calls],
     SimplifyAliasSubkindCallsPortProofs.v; [meet_claims_give_calls],
     SimplifyMeetClaimsCallsPortProofs.v).
   - [fold_meets_at_calls_gives_states]: from the two above.

   No function of the compiler is transcribed in this file. *)

From Stdlib Require Import ZArith List Bool.
Require Stdlib.Strings.String.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaMapSpec FlambdaValueSpec FlambdaSemanticsSpec FlambdaSubkindSpec
  FlambdaClosuresSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeGrammarProofs FlambdaTypeMeaningSpec FlambdaTypingEnv
  FlambdaTypingEnvSpec FlambdaTypingEnvKindedSpec FlambdaMeetSpec
  FlambdaMeetKeepsSpec FlambdaBindingTime FlambdaTypeWellFormedSpec.
From SimplifyPort Require Import Port_monad Kit_laws.
From SimplifyPort.decl Require Alloc_mode Flambda2_types Flambda_kind List
  Misc Or_bottom Stdlib_ Target_system.
From SimplifyPortAgainstModel Require Import FlambdaPortIntArithInvalidSpec
  SimplifyExprReadingsSpec SimplifyExprContractsSpec
  SimplifyTypingEnvContractsSpec SimplifyApplyContSpec
  SimplifyApplyContProofs SimplifyCodesSpec SimplifyCodesDecl
  SimplifyStatesSpec SimplifyStatesProofs SimplifyReachedSpec
  SimplifyReachedProofs SimplifyHeldLawsSpec SimplifyHeldLawsProofs
  SimplifyDeclCallsSpec SimplifyTextCallsSpec SimplifyListTactics
  SimplifyEnvironmentsPortSpec
  SimplifyJoinEquationsStatesSpec SimplifyJoinEquationsStatementsProofs
  SimplifyTermsCallsSpec SimplifyTermsCallsPortSpec
  SimplifyFoldLeftMap2TextSpec SimplifyFoldMeetsStatesSpec
  SimplifyFoldMeetsStatesProofs SimplifyMeetClaimsCallsSpec
  SimplifyMeetClaimsCallsPortSpec SimplifyMeetClaimsCallsPortProofs
  SimplifyAliasSubkindCallsSpec SimplifyAliasSubkindCallsPortSpec
  SimplifyAliasSubkindCallsPortProofs SimplifyFoldMeetsAtCallsSpec.
Import ListNotations.

(* ======================================================================== *)
(* 1. One step of the fold, from the premises on its calls                  *)
(* ======================================================================== *)

(* THE STEP, with what is asked of the rest by each of the two nests
   ([N], [N']) and what the walk goes on to show ([Q]). *)
Lemma fold_meet_step_wp_calls (starts : run_start -> Prop)
    (Rs : ocaml_state -> readings)
    (subkind_of : K.With_subkind.t -> option (flambda_kind * param_subkind))
    (good : good_type)
    (F : type_env_follow (record_states starts) Rs)
    (Hsv : good_meet_valued good) (Hkept : good_kept_by_meets good)
    (tenv tenv_i : Typing_env.t) (am : list simple)
    (km : list (flambda_kind * param_subkind)) (te : T.Typing_env.t)
    (ty : T.t) (t1 : flambda_type) (c : simple) (ks : K.With_subkind.t)
    (kind_m : flambda_kind) (sk_m : param_subkind)
    (N N' : T.Typing_env.t -> ocaml_state -> Prop)
    (Q : T.Typing_env.t * T.t -> ocaml_state -> Prop) (n : nat)
    (s0 : ocaml_state) :
  ok (record_states starts) s0 ->
  held (record_states starts) s0 te ->
  held (record_states starts) s0 ty ->
  held (record_states starts) s0 ks ->
  Datatypes.length am = Datatypes.length km ->
  met_chain good tenv tenv_i am km ->
  get_alias_opt t1 = Some c ->
  type_fits tenv t1 ->
  kind t1 = kind_m ->
  Typing_env.mem_simple (Some FlambdaBindingTime.Name_mode.normal) tenv c
  = true ->
  subkind_of ks = Some (kind_m, sk_m) ->
  env_reads (Rs s0) te tenv_i ->
  type_reads (Rs s0) ty t1 ->
  later_ok (record_states starts) s0
    (@None SimplifyPort.decl.Alloc_mode.For_types.t,
     SimplifyPort.decl.Target_system.Machine_width.mk_Sixty_four, ks)
    (T.unknown_with_subkind None
       SimplifyPort.decl.Target_system.Machine_width.mk_Sixty_four ks)
    (fun _ kind_ty s1 =>
       meet_keeps_calls (record_states starts) Rs te ty kind_ty s1
       /\ meet_terms_calls (record_states starts) Rs te ty kind_ty s1
       /\ later_ok (record_states starts) s1 (te, ty, kind_ty)
            (T.meet te ty kind_ty)
            (fun _ r s2 =>
               match r with
               | SimplifyPort.decl.Or_bottom.Bottom => N te s2
               | SimplifyPort.decl.Or_bottom.Ok (_, te') => N te' s2
               end)) ->
  subkind_type_witness_calls (record_states starts) Rs subkind_of None ks
    s0 ->
  later_ok (record_states starts) s0
    (@None SimplifyPort.decl.Alloc_mode.For_types.t,
     SimplifyPort.decl.Target_system.Machine_width.mk_Sixty_four, ks)
    (T.unknown_with_subkind None
       SimplifyPort.decl.Target_system.Machine_width.mk_Sixty_four ks)
    (fun _ kind_ty s1 =>
       meet_witness_calls (record_states starts) Rs te ty kind_ty s1
       /\ meet_alias_left_calls (record_states starts) Rs te ty kind_ty s1
       /\ later_ok (record_states starts) s1 (te, ty, kind_ty)
            (T.meet te ty kind_ty)
            (fun _ r s2 =>
               match r with
               | SimplifyPort.decl.Or_bottom.Bottom => N' te s2
               | SimplifyPort.decl.Or_bottom.Ok (_, te') => N' te' s2
               end)) ->
  (forall (te' : T.Typing_env.t) (ty' : T.t) (s2 : ocaml_state),
     ok (record_states starts) s2 ->
     grows (record_states starts) s0 s2 ->
     stays (record_states starts) s0 s2 ->
     held (record_states starts) s2 te' ->
     held (record_states starts) s2 ty' ->
     N te' s2 ->
     N' te' s2 ->
     alias_read (Rs s2) ty' c ->
     (exists tenv' : Typing_env.t,
        env_reads (Rs s2) te' tenv'
        /\ met_chain good tenv tenv' (am ++ [c]) (km ++ [(kind_m, sk_m)])) ->
     Q (te', ty') s2) ->
  wp
    (meets_fold_step
       SimplifyPort.decl.Target_system.Machine_width.mk_Sixty_four te ty ks)
    Q any_exn n s0.
Proof.
  intros Hok Hhte Hhty Hhks Hlen Hchain Hal Hfit1 Hk1 Hmemc Hsk Hte0 Hty0
    Hnest Hsub Hnest' Hrest.
  pose proof (fm_stays_laws starts) as L.
  pose proof (record_loop_keeps starts) as LK.
  pose proof (fm_held_width starts s0 Hok) as Hhw.
  assert
    (Hhx :
       held (record_states starts) s0
         (@None SimplifyPort.decl.Alloc_mode.For_types.t,
          SimplifyPort.decl.Target_system.Machine_width.mk_Sixty_four, ks))
    by held_solve L.
  unfold meets_fold_step.
  apply wp_bind.
  pose proof
    (wp_weaken _ _ _ _ any_exn n s0
       (Hsub n s0 Hok (stays_refl _ L s0) Hhx)
       (fun a s' H => H kind_m sk_m Hsk) (fun e s' _ => I)) as W1.
  pose proof (Hnest n s0 Hok (stays_refl _ L s0) Hhx) as W2.
  pose proof (Hnest' n s0 Hok (stays_refl _ L s0) Hhx) as W2'.
  pose proof
    (wp_weaken _ _ _ _ any_exn n s0
       (k_unknown _ LK None
          SimplifyPort.decl.Target_system.Machine_width.mk_Sixty_four ks n s0
          Hok Hhx)
       (fun a s' H => H) (fun e s' _ => I)) as W3.
  eapply wp_weaken;
    [exact
       (wp_and _ _ _ n s0 W1
          (wp_and _ _ _ n s0 W2 (wp_and _ _ _ n s0 W2' W3)))
    | | intros e s' _; exact I].
  clear W1 W2 W2' W3.
  intros kind_ty s1
    [(t2 & Ht2 & Hk2 & _ & Hnn2 & Hwf2 & Hsat2)
       [(Hkeeps & Hterms & Hnext)
          [(Hmwc & Halc & Hnext') (Hok1 & Hhkt & Hg1 & Hst1)]]].
  pose proof Hnn2 as (_ & _ & Htn2 & _ & _).
  destruct Hchain as [[Hk_i Hmem_i] Hmain].
  assert (Hte1 : env_reads (Rs s1) te tenv_i).
  { exact
      (proj2 (te_env_follows _ Rs F s0 s1 te tenv_i Hst1 Hhte) Hte0). }
  assert (Hty1 : type_reads (Rs s1) ty t1).
  { unfold type_reads. rewrite (te_type_follows _ Rs F s0 s1 ty Hst1 Hhty).
    exact Hty0. }
  assert (Hasked : meet_asked (Rs s1) te ty kind_ty tenv_i t1 t2).
  { split; [exact Hte1 | ]. split; [exact Hty1 | ]. split; [exact Ht2 | ].
    split; [exact (proj1 Hk_i) | ].
    split; [exact (proj1 (proj2 Hk_i) t1 Hfit1) | ].
    split; [exact (type_fits_names_nothing tenv_i t2 Hnn2 Hwf2) | ].
    rewrite Hk1, Hk2. reflexivity. }
  assert (Hhm : held (record_states starts) s1 (te, ty, kind_ty))
    by held_solve L.
  apply wp_bind.
  pose proof
    (wp_weaken _ _ _ _ any_exn n s1
       (Hmwc n s1 Hok1 (stays_refl _ L s1) Hhm)
       (fun a s2 H => H tenv_i t1 t2) (fun e s2 _ => I)) as W1.
  pose proof
    (wp_weaken _ _ _ _ any_exn n s1
       (Halc n s1 Hok1 (stays_refl _ L s1) Hhm)
       (fun a s2 H => H tenv_i t1 t2) (fun e s2 _ => I)) as W2.
  pose proof (Hkeeps n s1 Hok1 (stays_refl _ L s1) Hhm) as W3.
  pose proof (Hterms n s1 Hok1 (stays_refl _ L s1) Hhm) as W4.
  pose proof (Hnext n s1 Hok1 (stays_refl _ L s1) Hhm) as W5.
  pose proof (Hnext' n s1 Hok1 (stays_refl _ L s1) Hhm) as W5'.
  pose proof
    (wp_weaken _ _ _ _ any_exn n s1
       (k_meet _ LK te ty kind_ty n s1 Hok1 Hhm) (fun a s2 H => H)
       (fun e s2 _ => I)) as W6.
  eapply wp_weaken;
    [exact
       (wp_and _ _ _ n s1 W1
          (wp_and _ _ _ n s1 W2
             (wp_and _ _ _ n s1 W3
                (wp_and _ _ _ n s1 W4
                   (wp_and _ _ _ n s1 W5 (wp_and _ _ _ n s1 W5' W6))))))
    | | intros e s2 _; exact I].
  clear W1 W2 W3 W4 W5 W5' W6.
  intros r s2
    (Hw' & Hal' & Hkp' & Htm' & Hn' & Hn2' & (Hok2 & Hhr & Hg2 & Hst2)).
  apply wp_ret.
  assert (Hg02 : grows (record_states starts) s0 s2)
    by exact (grows_trans _ s0 s1 s2 Hg1 Hg2).
  assert (Hst02 : stays (record_states starts) s0 s2)
    by exact (stays_trans _ L s0 s1 s2 Hst1 Hst2).
  assert (Hty2 : type_reads (Rs s2) ty t1).
  { unfold type_reads. rewrite (te_type_follows _ Rs F s0 s2 ty Hst02 Hhty).
    exact Hty0. }
  destruct r as [[ty' te'] | ].
  - destruct (held_ok_parts _ LK s2 ty' te' Hok2 Hhr) as [Hhty' Hhte'].
    destruct (Hw' Hasked ty' te' eq_refl) as (tenv' & t & Hte2 & Ht & Hvals).
    assert
      (Hmemi :
         Typing_env.mem_simple (Some FlambdaBindingTime.Name_mode.normal)
           tenv_i c
         = true).
    { rewrite Hmem_i. exact Hmemc. }
    pose proof (Hal' Hasked c ty' te' Hal Hmemi eq_refl) as Hsame.
    destruct (Hkp' ty' te' tenv_i tenv' t1 t eq_refl Hte1 Hte2 Hty1 Ht)
      as (Hkept' & _ & _).
    pose proof (Htm' tenv_i t1 t2 Hasked ty' te' tenv' t eq_refl Hte2 Ht)
      as Hterms'.
    apply (Hrest te' ty' s2 Hok2 Hg02 Hst02 Hhte' Hhty' Hn' Hn2').
    + exists t1. split; [ | exact Hal]. rewrite Hsame. exact Hty2.
    + exists tenv'. split; [exact Hte2 | ].
      apply
        (met_chain_step good tenv tenv_i tenv' am km t1 t2 c kind_m sk_m Hsv
           Hkept Hlen (conj (conj Hk_i Hmem_i) Hmain) Hal Hk1 Hmemc Hsat2).
      * split; [exact Hkept' | exact Hterms'].
      * intros statics valuation v Hv Hs Htags Hs1 Hs2.
        destruct
          (Hvals statics valuation v
             (conj Hv
                (conj Hs
                   (conj Htags
                      (conj
                         (no_tag_names_of_blocks valuation t1
                            (tag_names_alias t1 c Hal))
                         (no_tag_names_of_blocks valuation t2 Htn2)))))
             Hs1 Hs2)
          as (valuation' & Hext & Hsat' & _ & Htags' & _).
        exists valuation'.
        split; [exact Hext | split; [exact Hsat' | exact Htags']].
  - apply
      (Hrest te ty s2 Hok2 Hg02 Hst02 (held_later _ s0 s2 te Hhte Hg02)
         (held_later _ s0 s2 ty Hhty Hg02) Hn' Hn2').
    + exists t1. split; [exact Hty2 | exact Hal].
    + exists tenv_i. split.
      * exact
          (proj2 (te_env_follows _ Rs F s0 s2 te tenv_i Hst02 Hhte) Hte0).
      * exact
          (met_chain_bottom good tenv tenv_i am km c (kind_m, sk_m) Hlen
             (conj (conj Hk_i Hmem_i) Hmain)).
Qed.

(* ======================================================================== *)
(* 2. The fold                                                              *)
(* ======================================================================== *)

(* THE INNER FUNCTION OF THE TEXT, FROM A STATE OF THE FOLD, with the
   two nests. *)
Lemma fold_meets_aux_calls (starts : run_start -> Prop)
    (Rs : ocaml_state -> readings)
    (subkind_of : K.With_subkind.t -> option (flambda_kind * param_subkind))
    (good : good_type)
    (F : type_env_follow (record_states starts) Rs)
    (Hsv : good_meet_valued good) (Hkept : good_kept_by_meets good)
    (Hrev : list_rev_claim)
    (f :
       T.Typing_env.t -> T.t -> K.With_subkind.t ->
       M (T.Typing_env.t * T.t))
    (Hf : runs_as_meets_fold_step f) (tenv : Typing_env.t) (n : nat) :
  forall (tys : list T.t) (kss : list K.With_subkind.t)
    (te : T.Typing_env.t) (res : list T.t) (am : list simple)
    (km : list (flambda_kind * param_subkind)) (tenv_i : Typing_env.t)
    (args_r : list simple) (kinds_r : list (flambda_kind * param_subkind))
    (s0 : ocaml_state),
    ok (record_states starts) s0 ->
    held (record_states starts) s0 te ->
    held (record_states starts) s0 tys ->
    held (record_states starts) s0 kss ->
    held (record_states starts) s0 res ->
    env_reads (Rs s0) te tenv_i ->
    Datatypes.length am = Datatypes.length km ->
    met_chain good tenv tenv_i am km ->
    Forall2 (alias_read (Rs s0)) res (rev am) ->
    Forall2 (alias_read (Rs s0)) tys args_r ->
    Forall2
      (fun ty k =>
         exists t : flambda_type,
           type_reads (Rs s0) ty t /\ type_fits tenv t /\ kind t = k)
      tys (map fst kinds_r) ->
    Forall
      (fun c =>
         Typing_env.mem_simple (Some FlambdaBindingTime.Name_mode.normal) tenv
           c
         = true)
      args_r ->
    Forall2 (fun ks k_m => subkind_of ks = Some k_m) kss kinds_r ->
    fold_meets_calls (record_states starts) Rs te tys kss s0 ->
    fold_meets_claims_calls (record_states starts) Rs subkind_of te tys kss
      s0 ->
    wp (fold_left_map2_aux_text f te res tys kss)
      (fun p s' =>
         exists tenv_u : Typing_env.t,
           env_reads (Rs s') (fst p) tenv_u
           /\ met_chain good tenv tenv_u (am ++ args_r) (km ++ kinds_r)
           /\ Forall2 (alias_read (Rs s')) (snd p) (am ++ args_r))
      any_exn n s0.
Proof.
  pose proof (fm_stays_laws starts) as L.
  induction tys as [ | ty tys IH];
    intros kss te res am km tenv_i args_r kinds_r s0 Hok Hhte Hhtys Hhkss
      Hhres Hte Hlen Hchain Hres Htys Hfk Hmem Hks Hnest Hnest2.
  - destruct args_r as [ | c args']; [ | inversion Htys].
    destruct kinds_r as [ | k0 kinds_r];
      [ | cbn [map] in Hfk; inversion Hfk].
    destruct kss as [ | ks kss]; [ | inversion Hks].
    cbn [fold_left_map2_aux_text].
    apply wp_bind.
    eapply wp_weaken;
      [exact
         (via_text_wp _ _ _ (fun r s' => r = rev res /\ s' = s0) n s0
            (Hrev T.t res) (wp_ret _ _ _ _ _ (conj eq_refl eq_refl)))
      | | intros e s' _; exact I].
    intros tmp1 s' [E1 E2]. subst tmp1 s'.
    apply wp_ret. cbn [fst snd].
    exists tenv_i. rewrite !app_nil_r.
    split; [exact Hte | split; [exact Hchain | ]].
    rewrite <- (rev_involutive am). apply Forall2_rev_both. exact Hres.
  - destruct args_r as [ | c args']; [inversion Htys | ].
    destruct kinds_r as [ | [kind_m sk_m] kinds'];
      [cbn [map] in Hfk; inversion Hfk | ].
    destruct kss as [ | ks kss']; [inversion Hks | ].
    apply Forall2_cons_iff in Htys. destruct Htys as [Hty_c Htys_rest].
    cbn [map fst] in Hfk.
    apply Forall2_cons_iff in Hfk.
    destruct Hfk as [(t1 & Ht1 & Hfit1 & Hk1) Hfk_rest].
    apply Forall2_cons_iff in Hks. destruct Hks as [Hsk Hks_rest].
    apply Forall_cons_iff in Hmem. destruct Hmem as [Hmemc Hmem_rest].
    destruct Hty_c as (t1' & Ht1' & Hal).
    assert (Et : t1' = t1).
    { unfold type_reads in Ht1, Ht1'. rewrite Ht1 in Ht1'.
      injection Ht1' as E'. exact (eq_sym E'). }
    subst t1'.
    apply held_types_cons in Hhtys. destruct Hhtys as [Hhty Hhtys].
    apply held_kinds_cons in Hhkss. destruct Hhkss as [Hhks Hhkss].
    cbn [fold_left_map2_aux_text].
    apply wp_bind.
    apply (wp_runs_as _ _ _ _ n s0 (Hf te ty ks n s0)).
    cbn [fold_meets_calls] in Hnest.
    cbn [fold_meets_claims_calls] in Hnest2.
    destruct Hnest2 as [Hsub Hnest2].
    refine
      (fold_meet_step_wp_calls starts Rs subkind_of good F Hsv Hkept tenv
         tenv_i am km te ty t1 c ks kind_m sk_m
         (fun te' s2 =>
            fold_meets_calls (record_states starts) Rs te' tys kss' s2)
         (fun te' s2 =>
            fold_meets_claims_calls (record_states starts) Rs subkind_of te'
              tys kss' s2)
         _ n s0 Hok Hhte Hhty Hhks Hlen Hchain Hal Hfit1 Hk1 Hmemc Hsk Hte
         Ht1 Hnest Hsub Hnest2 _).
    intros te' ty' s2 Hok2 Hg2 Hst2 Hhte' Hhty' Hn' Hn2' Hal'
      (tenv' & Hte' & Hch').
    cbv beta iota.
    assert (Hhres2 : held (record_states starts) s2 (ty' :: res))
      by held_solve L.
    assert
      (Hlen2 :
         Datatypes.length (am ++ [c])
         = Datatypes.length (km ++ [(kind_m, sk_m)])).
    { rewrite !length_app, Hlen. reflexivity. }
    assert
      (Hres2 : Forall2 (alias_read (Rs s2)) (ty' :: res) (rev (am ++ [c]))).
    { rewrite rev_unit. constructor; [exact Hal' | ].
      exact
        (aliases_read_carried _ Rs F s0 s2 res (rev am) Hst2 Hhres Hres). }
    eapply wp_weaken;
      [exact
         (IH kss' te' (ty' :: res) (am ++ [c]) (km ++ [(kind_m, sk_m)]) tenv'
            args' kinds' s2 Hok2 Hhte'
            (held_later _ s0 s2 tys Hhtys Hg2)
            (held_later _ s0 s2 kss' Hhkss Hg2) Hhres2 Hte' Hlen2 Hch' Hres2
            (aliases_read_carried _ Rs F s0 s2 tys args' Hst2 Hhtys
               Htys_rest)
            (kinded_read_carried _ Rs F s0 s2 tenv tys (map fst kinds') Hst2
               Hhtys Hfk_rest)
            Hmem_rest Hks_rest Hn' Hn2')
      | | intros e s' _; exact I].
    intros p s' (tenv_u & H1 & H2 & H3).
    rewrite <- (app_assoc am) in H2, H3. rewrite <- (app_assoc km) in H2.
    cbn [app] in H2, H3.
    exists tenv_u. split; [exact H1 | split; [exact H2 | exact H3]].
Qed.

Theorem fold_meets_at_calls : fold_meets_at_calls_statement.
Proof.
  intros starts Rs subkind_of good F Hclaim Hrev Hsv Hkept f Hf te tys kss
    tenv args_m kinds Hfits Hmem Hks n s Hok Hheld.
  pose proof (fm_stays_laws starts) as L.
  cbv beta.
  apply (wp_runs_as _ _ _ _ n s (Hclaim _ _ _ _ f te tys kss n s)).
  unfold fold_left_map2_text.
  apply wp_premise_in. intros Hte.
  apply wp_premise_in. intros Htys.
  apply wp_premise_in. intros Hfk.
  apply wp_premise_in. intros Hnest.
  apply wp_premise_in. intros Hnest2.
  held_split L.
  eapply wp_weaken;
    [exact
       (fold_meets_aux_calls starts Rs subkind_of good F Hsv Hkept Hrev f Hf
          tenv n tys kss te [] [] [] tenv args_m kinds s Hok
          ltac:(held_solve L) ltac:(held_solve L) ltac:(held_solve L)
          ltac:(held_solve L) Hte eq_refl (met_chain_nil good tenv Hfits)
          (Forall2_nil _) Htys Hfk Hmem Hks Hnest Hnest2)
    | | intros e s' _; exact I].
  intros p s' (tenv_u & Hu1 & Hu2 & Hu3).
  exists tenv_u. split; [exact Hu1 | split; [exact Hu2 | exact Hu3]].
Qed.

(* ======================================================================== *)
(* 3. From the three groups                                                 *)
(* ======================================================================== *)

Theorem claims_give_fold_meets_claims_calls : claims_give_fold_meets_claims_calls_statement.
Proof.
  intros St Rs subkind_of HS HM HK te tys.
  revert te.
  induction tys as [ | ty tys IH]; intros te kss s0;
    destruct kss as [ | ks kss]; cbn [fold_meets_claims_calls]; try exact I.
  split; [exact (subkind_claims_give_calls St Rs subkind_of HS None ks s0) | ].
  intros n s Hok Hst Hheld. unfold wp, ends.
  destruct
    (Port_monad.run
       (T.unknown_with_subkind None
          SimplifyPort.decl.Target_system.Machine_width.mk_Sixty_four ks)
       n s)
    as [kind_ty s1 | e s1 | ]; [ | exact I | exact I].
  split; [exact (proj1 (meet_claims_give_calls St Rs HM te ty kind_ty s1)) | ].
  split;
    [exact (meet_kept_claims_give_alias_left_calls St Rs HK te ty kind_ty s1)
    | ].
  intros n' s' Hok' Hst' Hh'. unfold wp, ends.
  destruct (Port_monad.run (T.meet te ty kind_ty) n' s')
    as [answer s2 | e s2 | ]; [ | exact I | exact I].
  destruct answer as [[ty' te'] | ].
  - exact (IH te' kss s2).
  - exact (IH te kss s2).
Qed.

Theorem fold_meets_at_calls_gives_states : fold_meets_at_calls_gives_states_statement.
Proof.
  intros H starts Rs subkind_of good F Hclaim Hrev HS HM HKc Hsv Hkept f Hf
    te tys kss tenv args_m kinds Hfits Hmem Hks n s Hok Hheld.
  cbv beta.
  eapply wp_weaken;
    [exact
       (H starts Rs subkind_of good F Hclaim Hrev Hsv Hkept f Hf te tys kss
          tenv args_m kinds Hfits Hmem Hks n s Hok Hheld)
    | | intros e s' _; exact I].
  cbv beta. intros p s' Hp Hte Htys Hfk Hnest.
  exact
    (Hp Hte Htys Hfk Hnest
       (claims_give_fold_meets_claims_calls _ Rs subkind_of HS HM HKc te tys
          kss s)).
Qed.

Print Assumptions fold_meets_at_calls.
Print Assumptions claims_give_fold_meets_claims_calls.
Print Assumptions fold_meets_at_calls_gives_states.
