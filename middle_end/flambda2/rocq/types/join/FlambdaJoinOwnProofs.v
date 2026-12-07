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

(* The proofs of the statements of FlambdaJoinOwnSpec.v. This file
   needs no review.

   Four proofs are proofs that were in the model, adapted to the
   second contract of the meet taken on the runs admitted:
   - [last_phase_satisfied_on_runs] is [last_phase_satisfied]
     (FlambdaJoinMeetProofs.v): the two extensions are added by the
     theorem of the meet's environment on the runs of a predicate
     ([add_env_extension_on], FlambdaMeetRunsProofs.v), and the run
     is admitted where the last phase starts (a premise) and where
     it ends (one conclusion more);
   - [join_with_admits_use_on_runs] is [model_join_with_admits_use]
     of the same file, with that lemma;
   - [join_on_runs_admits] is [join_with_admits_brought_in]
     (FlambdaJoinBroughtInProofs.v), with that lemma, and with the
     proof that the run is admitted where the last phase starts;
   - [join_on_runs_admits_on] is [join_with_admits_brought_in_on] of
     the same file, with that theorem.
   The other proofs are of the three meets, of the join of the uses
   with a meet that answers more, and of the model's own join. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList OxCamlOption.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaContainerTypesSpec FlambdaContainerTypesProofs FlambdaSemanticsSpec
  FlambdaClosuresSpec
  FlambdaNameAbstractionSpec FlambdaNameAbstractionProofs.
From OxCamlFlambda2Types Require Import FlambdaMeetScopesProofs
  FlambdaMeetFuelSpec FlambdaMeetFuelProofs FlambdaMeetClosuresSpec
  FlambdaMeetClosuresProofs FlambdaMeetExamplesProofs FlambdaEnvAliases
  FlambdaEnvAliasesSpec FlambdaEnvAliasesProofs
  FlambdaTypingEnvOperationsSpec FlambdaTypingEnvOperationsProofs
  FlambdaTypingEnvProofs FlambdaTypeMeaningProofs.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeGrammarProofs FlambdaTypeWellFormedSpec
  FlambdaTypeMeaningSpec FlambdaTypeEqualSpec FlambdaTypeEqualProofs
  FlambdaBindingTime FlambdaTypingEnv FlambdaTypingEnvSpec
  FlambdaTypingEnvInvariantSpec FlambdaTypingEnvInvariantProofs
  FlambdaTypingEnvKindedSpec FlambdaTypingEnvKindedProofs FlambdaJoinEnv
  FlambdaJoinSpec FlambdaJoinEnvSpec FlambdaJoinEnvProofs
  FlambdaJoinStateSpec FlambdaJoinStateProofs FlambdaJoinDefineSpec
  FlambdaJoinDefineProofs FlambdaJoinFitsSpec FlambdaJoinFitsProofs
  FlambdaJoinAddsSpec FlambdaJoinAddsProofs FlambdaJoinKindsSpec
  FlambdaJoinKindsProofs FlambdaJoinNamesSpec FlambdaJoinNamesProofs
  FlambdaTypeAliasKindsSpec FlambdaTypeAliasKindsProofs FlambdaJoinTypes
  FlambdaJoinTypesSpec FlambdaJoinTypesWithEnvSpec
  FlambdaJoinTypesWithEnvProofs FlambdaMeetGrammar FlambdaExpandHead
  FlambdaExpandHeadSpec FlambdaExpandHeadProofs FlambdaMeetEnv FlambdaMeet
  FlambdaMeetSpec FlambdaMeetStepsSpec FlambdaMeetStepsProofs
  FlambdaMeetEnvSpec FlambdaMeetEnvProofs FlambdaJoinMeet
  FlambdaJoinMeetSpec FlambdaJoinMeetProofs FlambdaJoinWellFormedSpec
  FlambdaJoinWellFormedProofs FlambdaJoinEquationNamesSpec
  FlambdaJoinEquationNamesProofs FlambdaMeetKeepsSpec FlambdaMeetKeepsProofs
  FlambdaMeetTermsSpec FlambdaMeetTermsProofs FlambdaJoinMeetFitsSpec
  FlambdaJoinMeetFitsProofs FlambdaMeetExamplesSpec FlambdaJoinEnvSpec
  FlambdaJoinProofs FlambdaJoinRepairSpec FlambdaJoinRepairProofs
  FlambdaJoinInTermsSpec FlambdaJoinInTermsProofs FlambdaJoinBroughtInSpec
  FlambdaJoinBroughtInProofs FlambdaMeetTerminationSpec
  FlambdaMeetTerminationProofs FlambdaMeetRunsSpec FlambdaMeetRunsProofs
  FlambdaJoinMeetChecked FlambdaJoinMeetCheckedSpec
  FlambdaJoinMeetCheckedProofs FlambdaJoinMeetOwnSpec FlambdaJoinMeetOwnProofs
  FlambdaJoinOwnSpec.
Import ListNotations.

(* ======================================================================== *)
(* The last phase, on the runs admitted                                     *)
(* ======================================================================== *)

(* [last_phase_satisfied_statement] (FlambdaJoinMeetSpec.v) with the
   contract of the meet on the runs admitted, for a run that is
   admitted in the environment in which the variables are defined;
   and the run is admitted at the target. *)
Lemma last_phase_satisfied_on_runs :
  ∀ (tenv : Typing_env.t) (fuel : nat) (source : Typing_env.t)
    (s : Join_env.t) (relations : Join_env.inverse_relations)
    (mh : meet_expanded_head) (menv menv1 target : Meet_env.t)
    (kept : list (variable * flambda_kind))
    (equations relation_equations : list (name * flambda_type))
    (definitions : finite_map (Simples_in_joined_envs.t * flambda_kind))
    (index : Index.t) (use : Typing_env.t) (statics : static_env)
    (valuation : env),
    state_true source s ->
    relations_hold s relations ->
    relations_nonempty relations ->
    state_scoped s ->
    state_kinded s ->
    joined_envs_are typing_env_invariant s ->
    joined_envs_are typing_env_kinded s ->
    symbols_of_joined_envs_in_source source s ->
    equations_kinded s ->
    relations_kinded s relations ->
    Meet_env.typing_env menv = source ->
    typing_env_fits (Meet_env.typing_env menv) ->
    (∀ x : variable,
       x ∈ names_to_avoid s ->
       among x (Meet_env.names_to_avoid menv) = true) ->
    last_phase_adds tenv fuel s relations kept equations relation_equations
      definitions ->
    let menv0 :=
      variables_defined meet_env_functions menv
        (Bindings_in_target_env.imported_variables_in_order
           (Join_env.bindings s)
         ++ kept)
    in
    types_fit_otherwise (Meet_env.typing_env menv0)
      (equations ++ relation_equations) ->
    meet_expanded_head_keeps mh ->
    meet_expanded_head_sound_on run_admitted mh ->
    Meet_env.add_env_extension menv0 (Env_extension equations) mh
    = Some menv1 ->
    Meet_env.add_env_extension menv1 (Env_extension relation_equations) mh
    = Some target ->
    Join_env.joined_env s index = Some use ->
    statics_valid statics ->
    typing_env_satisfied_strictly statics valuation source ->
    typing_env_satisfied_strictly statics valuation use ->
    tags_at s use statics valuation ->
    aliases_have_values s index use valuation ->
    relation_scrutinees_have_values s relations index use valuation ->
    let tv := target_valuation s index use valuation in
    (∀ (n : name) (ty : flambda_type),
       (n, ty) ∈ equations ++ relation_equations ->
       ∃ v : value, value_of_name tv n = Some v) ->
    run_admitted statics tv (Meet_env.typing_env menv0) ->
    ∃ valuation' : env,
      extended_from use valuation valuation'
      ∧ typing_env_satisfied_strictly statics valuation'
          (Meet_env.typing_env target)
      ∧ keeps_equations_valued source (Meet_env.typing_env target) valuation
          valuation'
      ∧ extended_from source valuation valuation'
      ∧ definitions_hold definitions index valuation valuation'
      ∧ run_admitted statics valuation' (Meet_env.typing_env target).
Proof.
  intros tenv fuel source s relations mh menv menv1 target kept equations
    relation_equations definitions index use statics valuation Htrue
    Hrelations Hnonempty Hscoped Hstate Hinvariant Henvs Hsymbols HX HR
    Hsource Hfits Hnames Hadds menv0 Hrest Hmh Hsound Hadd1 Hadd2 Huse
    Hstatics Hsat_source Hsat_use Htags Haliases Hscrutinees tv Hvalued
    Hgood0.
  pose proof (proj1 Htrue) as Hvalid.
  (* The equations are true. *)
  destruct (last_phase_adds_true tenv fuel source s relations kept equations
              relation_equations definitions Htrue Hstate Henvs Hrelations
              Hnonempty Hadds index use statics valuation Huse Hsat_use Htags
              Haliases Hscrutinees) as [Htrue1 [Htrue2 Hdefs_tv]].
  fold tv in Htrue1, Htrue2, Hdefs_tv.
  (* The extensions fit. *)
  destruct (last_phase_kept tenv fuel source s relations mh menv menv1 target
              kept equations relation_equations definitions Htrue Hrelations
              Hnonempty Hscoped Hstate Hinvariant Henvs Hsymbols HX HR Hsource
              Hfits Hadds Hrest Hmh Hadd1 Hadd2) as [Hkept0 [Hstep1 Hstep2]].
  fold menv0 in Hkept0, Hstep1.
  destruct (last_phase_names_known tenv fuel source s relations menv kept
              equations relation_equations definitions Htrue Hrelations
              Hnonempty Hscoped Hsource Hfits Hadds) as [_ Hknown].
  fold menv0 in Hknown.
  pose proof (last_phase_kinds_known tenv fuel source s relations menv kept
                equations relation_equations definitions Htrue Hrelations
                Hnonempty Hscoped Hstate Hinvariant Henvs Hsymbols HX HR
                Hsource Hfits Hadds) as Hkinds.
  cbv zeta in Hkinds. fold menv0 in Hkinds.
  assert (Hall :
            ∀ (n : name) (ty : flambda_type),
              (n, ty) ∈ equations ++ relation_equations ->
              Typing_env.mem None (Meet_env.typing_env menv0) n = true
              ∧ type_fits (Meet_env.typing_env menv0) ty
              ∧ simple_of_kind (Meet_env.typing_env menv0) (simple_of_name n)
                  (kind ty)).
  { intros n ty Hin.
    destruct (Hknown n ty Hin) as [Hn Hvars].
    destruct (Hkinds n ty Hin) as [Hkind Hkinded].
    destruct (Hrest n ty Hin) as [Hwf Heqs].
    split; [ exact Hn | ]. split; [ | exact Hkind ].
    split; [ exact Hwf | ]. split; [ exact Hvars | ].
    split; [ exact Hkinded | exact Heqs ]. }
  pose proof (meet_env_extends_tenv _ _ (proj1 (proj1 Hstep1))) as Hextends1.
  (* The valuation of the target satisfies the source. *)
  destruct (target_valuation_extends_at s index use valuation Hvalid Huse)
    as [_ Hagrees].
  rewrite (proj2 (proj2 Htrue)) in Hagrees. fold tv in Hagrees.
  assert (Hsat_tv : typing_env_satisfied_strictly statics tv source).
  { apply (satisfied_but_coincide (fun _ => False) statics valuation tv source);
      [ | exact Hsat_source ].
    intros x Hx. symmetry. apply Hagrees.
    apply mentions_known; [ | exact Hx ].
    rewrite <- Hsource. exact (proj1 Hfits). }
  (* And the environment with the variables defined. *)
  destruct (last_phase_adds_kept tenv fuel s relations kept equations
              relation_equations definitions Hadds) as [Hdistinct Hkept].
  destruct Hvalid
    as [[_ [Hknown_avoided _]] [Hnew [[Hrecorded _] [_ Himports]]]].
  assert (Hsat0 :
            typing_env_satisfied_strictly statics tv
              (Meet_env.typing_env menv0)).
  { apply variables_defined_satisfied.
    - rewrite Hsource. exact Hsat_tv.
    - intros x k v Hin Hv. apply in_app_or in Hin.
      destruct Hin as [Hin | Hin].
      + (* A variable brought in. *)
        pose proof (in_order_lookup _ _ _ Hin) as Himported.
        assert (Hi : is_imported s x).
        { apply is_bound_lookup. exists k. exact Himported. }
        destruct (Himports x Hi) as [Hunknown _].
        unfold tv in Hv. rewrite lookup_target_valuation in Hv.
        destruct (value_of_definition s index valuation x) as [w | ]
          eqn:Hdefinition.
        { exfalso. unfold value_of_definition in Hdefinition.
          destruct (lookup x (Join_env.definitions_of_existentials s))
            as [[simples k'] | ] eqn:Hd; [ | discriminate ].
          pose proof (Hrecorded x simples k' Hd) as He.
          destruct (Hnew x (proj2 (is_bound_lookup _ _) (ex_intro _ k' He)))
            as [_ Huses].
          destruct (Himports x Hi) as [_ [index' [use' [Huse' Hknows']]]].
          exact (Huses index' use' Huse' Hknows'). }
        destruct (known_to s use x) eqn:Hknown_to; [ | discriminate ].
        unfold known_to in Hknown_to. apply orb_true_iff in Hknown_to.
        destruct Hknown_to as [Hk | Hk]; [ | exfalso; exact (Hunknown Hk) ].
        exact (simple_of_kind_value statics valuation use (Var x) k v
                 (Henvs index use Huse) Hsat_use
                 (proj1 (proj2 Hstate) x k index use Himported Huse Hk) Hv).
      + (* A variable made. *)
        exact (existential_value_kind s x k index use statics valuation v
                 (proj1 Htrue) Hstate Henvs
                 (in_order_lookup _ _ _ (Hkept _ Hin)) Huse Hsat_use Hv). }
  (* The first extension. *)
  assert (Hext1 :
            env_extension_fits (Meet_env.typing_env menv0)
              (Env_extension equations)
            ∧ env_extension_kinded (Meet_env.typing_env menv0)
                (Env_extension equations)).
  { split; intros n ty Hlookup;
      destruct (Hall n ty
                  (in_or_app _ _ _ (or_introl (lookup_among _ _ _ Hlookup))))
      as [Hn [Hty Hk]]; [ split; assumption | exact Hk ]. }
  destruct (add_env_extension_on run_admitted mh statics tv menv0 menv1
              (Env_extension equations) run_admitted_handed_on Hmh Hsound
              (proj2 Hkept0) (proj1 Hext1) (proj2 Hext1) Hstatics
              (conj Hsat0 Hgood0)
              (equations_true_with_values statics tv equations Htrue1
                 (fun n ty Hin =>
                    Hvalued n ty (in_or_app _ _ _ (or_introl Hin))))
              Hadd1)
    as [valuation1 [Hfrom1 [[Hsat1 Hgood1] Hvalued1]]].
  (* The second. *)
  assert (Hext2 :
            env_extension_fits (Meet_env.typing_env menv1)
              (Env_extension relation_equations)
            ∧ env_extension_kinded (Meet_env.typing_env menv1)
                (Env_extension relation_equations)).
  { split; intros n ty Hlookup;
      destruct (Hall n ty
                  (in_or_app _ _ _ (or_intror (lookup_among _ _ _ Hlookup))))
      as [Hn [Hty Hk]].
    - split; [ exact (tenv_extends_mem _ _ _ Hextends1 Hn)
             | exact (tenv_extends_type_fits _ _ _ Hextends1 Hty) ].
    - exact (proj1 (proj2 (proj2 (proj2 (proj2 Hextends1)))) _ _ Hk). }
  assert (Hsatisfied2 :
            env_extension_satisfied statics valuation1
              (Env_extension relation_equations)).
  { assert (Hcoincide :
              ∀ x : variable,
                x
                ∈ free_variables_of_env_extension
                    (Env_extension relation_equations) ->
                lookup x tv = lookup x valuation1).
    { intros x Hx. symmetry. apply Hfrom1.
      cbn [free_variables_of_env_extension] in Hx.
      apply in_flat_map in Hx. destruct Hx as [[n ty] [Hin Hx]].
      cbn [fst snd] in Hx.
      destruct (Hall n ty (in_or_app _ _ _ (or_intror Hin)))
        as [Hn [[_ [Hvars _]] _]].
      apply in_app_or in Hx. destruct Hx as [Hx | Hx].
      - destruct n as [y | sym]; [ | destruct Hx ].
        destruct Hx as [<- | []]. exact Hn.
      - exact (Hvars x Hx). }
    apply (proj1 (env_extension_satisfied_coincide statics tv valuation1
                    (Env_extension relation_equations) Hcoincide)).
    exact (equations_true_with_values statics tv relation_equations Htrue2
             (fun n ty Hin =>
                Hvalued n ty (in_or_app _ _ _ (or_intror Hin)))). }
  destruct (add_env_extension_on run_admitted mh statics valuation1 menv1
              target (Env_extension relation_equations)
              run_admitted_handed_on Hmh Hsound (proj2 (proj1 Hstep1))
              (proj1 Hext2) (proj2 Hext2) Hstatics (conj Hsat1 Hgood1)
              Hsatisfied2 Hadd2)
    as [valuation2 [Hfrom2 [[Hsat2 Hgood2] Hvalued2]]].
  (* The valuation: that one on what the target knows, the one given
     elsewhere. *)
  set (tenv2 := Meet_env.typing_env target) in *.
  exists (patched tenv2 valuation2 valuation).
  split; [ | split; [ | split; [ | split; [ | split ] ] ] ].
  - intros x Hx. rewrite lookup_patched.
    destruct (Typing_env.mem None tenv2 (Name_var x)) eqn:H2;
      [ | reflexivity ].
    assert (Hnames_x : among x (Meet_env.names_to_avoid menv0) = true).
    { destruct (target_variables_defined s menv kept (proj1 Htrue)
                  (eq_trans Hsource (eq_sym (proj2 (proj2 Htrue)))) Hfits
                  Hkept Hdistinct) as [_ [_ [_ Hnames0]]].
      fold menv0 in Hnames0. rewrite Hnames0. apply Hnames.
      exact (Hknown_avoided index use x Huse Hx). }
    destruct (Typing_env.mem None (Meet_env.typing_env menv0) (Name_var x))
      eqn:H0.
    + rewrite (Hfrom2 x (tenv_extends_mem _ _ _ Hextends1 H0)).
      rewrite (Hfrom1 x H0).
      apply (target_valuation_known s index use valuation x (proj1 Htrue)
               Huse).
      unfold known_to. rewrite Hx. reflexivity.
    + exfalso.
      destruct (Typing_env.mem None (Meet_env.typing_env menv1) (Name_var x))
        eqn:H1.
      * destruct (proj2 Hstep1 x H1 H0) as [Hnew1 _].
        rewrite Hnames_x in Hnew1. discriminate Hnew1.
      * destruct (proj2 Hstep2 x H2 H1) as [Hnew2 _].
        destruct (proj1 (proj1 Hstep1)) as (_ & _ & _ & _ & _ & _ & Hav & _).
        rewrite (Hav x Hnames_x) in Hnew2. discriminate Hnew2.
  - apply (satisfied_but_coincide (fun _ => False) statics valuation2
             (patched tenv2 valuation2 valuation) tenv2); [ | exact Hsat2 ].
    intros x Hx. rewrite lookup_patched.
    rewrite (mentions_known tenv2 x (proj1 (proj2 (proj1 Hstep2))) Hx).
    reflexivity.
  - (* The equations are on names that have values. *)
    intros cut_after Hcut.
    apply (equations_valued_extended tenv2 cut_after valuation2);
      [ exact (proj1 (proj2 (proj1 Hstep2))) | | ].
    { intros x Hx. rewrite lookup_patched, Hx. reflexivity. }
    apply Hvalued2. apply Hvalued1.
    destruct (target_variables_fresh s menv kept (proj1 Htrue)
                (eq_trans Hsource (eq_sym (proj2 (proj2 Htrue)))) Hkept
                Hdistinct) as [Hnodup Hfresh].
    apply (variables_defined_valued tv _ menv Hfits Hnodup Hfresh).
    rewrite Hsource.
    apply (equations_valued_extended source cut_after valuation tv);
      [ rewrite <- Hsource; exact (proj1 Hfits) | | exact Hcut ].
    intros x Hx. exact (Hagrees x Hx).
  - (* What the source knows. *)
    intros x Hx. rewrite lookup_patched.
    assert (H0 : Typing_env.mem None (Meet_env.typing_env menv0) (Name_var x)
                 = true).
    { apply (tenv_extends_mem _ _ _
               (meet_env_extends_tenv _ _ (proj1 Hkept0))).
      rewrite Hsource. exact Hx. }
    pose proof (tenv_extends_mem _ _ _ Hextends1 H0) as H1.
    pose proof (tenv_extends_mem _ _ _
                  (meet_env_extends_tenv _ _ (proj1 (proj1 Hstep2))) H1)
      as H2.
    change (Typing_env.mem None tenv2 (Name_var x) = true) in H2.
    rewrite H2, (Hfrom2 x H1), (Hfrom1 x H0). exact (Hagrees x Hx).
  - (* The definitions: each is of a variable that the environment in
       which the variables are defined knows. *)
    intros x simples kind simple v Hx Hfind Hv. rewrite lookup_patched.
    pose proof (last_phase_adds_definitions tenv fuel source s relations kept
                  equations relation_equations definitions Htrue
                  (scoped_aliases_not_made s (proj1 Htrue) (proj2 Hscoped))
                  Hadds x _ Hx) as Hfinal.
    destruct (target_variables_defined s menv kept (proj1 Htrue)
                (eq_trans Hsource (eq_sym (proj2 (proj2 Htrue)))) Hfits Hkept
                Hdistinct) as [_ [Hmem0 _]].
    fold menv0 in Hmem0.
    pose proof (proj1 (Hmem0 x) Hfinal) as H0.
    pose proof (tenv_extends_mem _ _ _ Hextends1 H0) as H1.
    pose proof (tenv_extends_mem _ _ _
                  (meet_env_extends_tenv _ _ (proj1 (proj1 Hstep2))) H1)
      as H2.
    change (Typing_env.mem None tenv2 (Name_var x) = true) in H2.
    rewrite H2, (Hfrom2 x H1), (Hfrom1 x H0).
    exact (Hdefs_tv x simples kind simple v Hx Hfind Hv).
  - (* The run is admitted at the target. *)
    apply (admitted_extended statics tenv2 valuation2);
      [ exact (proj1 (proj1 (proj2 (proj1 Hstep2))))
      |
      | exact (conj Hsat2 Hgood2) ].
    intros x Hx. rewrite lookup_patched, Hx. reflexivity.
Qed.

(* [model_join_with_admits_use_statement] (FlambdaJoinMeetSpec.v) in
   the same way. *)
Lemma join_with_admits_use_on_runs :
  ∀ (A : Type) (join_choices : Join_env.choices) (join_depth : nat)
    (fuel : fuels) (mh : meet_expanded_head) (avoid : list variable)
    (inputs : join_inputs A) (target : Typing_env.t) (analysis : Analysis.t A)
    (envs : Joined_envs.t) (s3 : Join_env.t)
    (relations3 : Join_env.inverse_relations)
    (kept : list (variable * flambda_kind))
    (equations relation_equations : list (name * flambda_type))
    (definitions : finite_map (Simples_in_joined_envs.t * flambda_kind))
    (index : Index.t) (use : Typing_env.t) (statics : static_env)
    (valuation : env),
    meet_expanded_head_keeps mh ->
    meet_expanded_head_sound_on run_admitted mh ->
    join_inputs_well_formed typing_env_invariant avoid inputs ->
    uses_kinded inputs ->
    uses_agree_with_source_on_kinds inputs ->
    typing_env_fits (source inputs) ->
    model_join_with join_choices join_depth fuel mh avoid inputs
    = Some (target, analysis) ->
    model_join_run join_choices join_depth fuel avoid inputs envs s3
      relations3 kept equations relation_equations definitions ->
    types_fit_otherwise
      (Meet_env.typing_env (model_join_defined inputs s3 kept))
      (equations ++ relation_equations) ->
    use_at inputs index use ->
    Typing_env.is_bottom use = false ->
    statics_valid statics ->
    typing_env_satisfied_strictly statics valuation use ->
    typing_env_satisfied_strictly statics valuation (source inputs) ->
    tags_at s3 use statics valuation ->
    aliases_have_values s3 index use valuation ->
    relation_scrutinees_have_values s3 relations3 index use valuation ->
    (∀ (n : name) (ty : flambda_type),
       (n, ty) ∈ equations ++ relation_equations ->
       ∃ v : value,
         value_of_name (target_valuation s3 index use valuation) n = Some v) ->
    run_admitted statics (target_valuation s3 index use valuation)
      (Meet_env.typing_env (model_join_defined inputs s3 kept)) ->
    ∃ valuation' : env,
      typing_env_satisfied_strictly statics valuation' target
      ∧ agrees_on_known use valuation valuation'
      ∧ agrees_on_known (source inputs) valuation valuation'
      ∧ definitions_hold (Analysis.definitions_in_joined_envs analysis) index
          valuation valuation'
      ∧ definitions_hold
          (Analysis.canonical_definitions_at_normal_mode analysis) index
          valuation valuation'
      ∧ run_admitted statics valuation' target.
Proof.
  intros A join_choices join_depth fuel mh avoid inputs target
    analysis envs s3 relations3 kept equations relation_equations definitions
    index use statics valuation Hmh Hsound Hinputs Hkinded Hagree Hfits Hjoin
    Hrun Hrest Hat Hbottom Hstatics Hsat_use Hsat_source Htags Haliases_v
    Hscrutinees Hvalued Hgood0.
  pose proof Hrun
    as [s1 [s2 [relations2 [Hcut [Haliases [Hdelayed [Hloop Hadds]]]]]]].
  change (Join_env.cut_for_joins (cut_after inputs) (numbered_uses inputs)
          = Some envs) in Hcut.
  destruct (inputs_first_phases join_choices join_depth fuel avoid inputs envs
              s1 s2 s3 relations2 relations3 Hinputs Hkinded Hagree Hcut
              Haliases Hdelayed Hloop)
    as (Htrue3 & Hrelations3 & Hgrows3 & Hstate3 & Hnonempty3 & Hscoped3 & HX
        & HR & Hnames_kept & Hmade & Huse3 & Hinvariant3 & Hkinded3
        & Hsymbols3).
  assert (Huse : Join_env.joined_env s3 index = Some use).
  { apply Huse3. split; [ exact Hat | exact Hbottom ]. }
  assert (Hempty : Keyed.is_empty envs = false).
  { pose proof Huse as Huse0. rewrite (proj1 Hgrows3) in Huse0.
    destruct envs; [ discriminate Huse0 | reflexivity ]. }
  destruct (join_with_replayed join_choices join_depth fuel mh
              avoid inputs target analysis envs s3 relations3 kept equations
              relation_equations definitions Hjoin Hrun Hempty)
    as [menv1 [target_env [Hadd1 [Hadd2 [-> [at_normal_mode [Hnormal
          [Hdefinitions Hat_normal]]]]]]]].
  unfold model_join_defined in Hrest, Hadd1, Hgood0.
  set (menv_a :=
         Meet_env.with_names_to_avoid (Meet_env.create (source inputs))
           (Bindings_in_target_env.names_to_avoid (Join_env.bindings s3)))
    in *.
  destruct (last_phase_satisfied_on_runs _ (fuel_of_env fuel) (source inputs) s3
              relations3 mh menv_a menv1 target_env kept equations
              relation_equations definitions index use statics valuation
              Htrue3 Hrelations3 Hnonempty3 Hscoped3 Hstate3 Hinvariant3
              Hkinded3 Hsymbols3 HX HR eq_refl Hfits
              (fun x Hx => proj2 (among_In _ _) Hx) Hadds Hrest Hmh Hsound
              Hadd1 Hadd2 Huse Hstatics Hsat_source Hsat_use Htags Haliases_v
              Hscrutinees Hvalued Hgood0)
    as [valuation' [Hfrom [Hsat [_ [Hfrom_source [Hdefs Hgood]]]]]].
  exists valuation'. split; [ exact Hsat | ].
  split; [ exact Hfrom | ]. split; [ exact Hfrom_source | ].
  rewrite Hdefinitions, Hat_normal. split; [ exact Hdefs | ].
  split; [ | exact Hgood ].
  apply (definitions_at_normal_mode_hold envs definitions at_normal_mode index
           use statics valuation valuation' Hnormal); [ | exact Hsat_use
                                                        | exact Hdefs ].
  rewrite (proj1 Hgrows3) in Huse. exact Huse.
Qed.

(* ======================================================================== *)
(* The join with a meet that is given, on the runs admitted                 *)
(* ======================================================================== *)

Theorem join_on_runs_admits : join_on_runs_admits_statement.
Proof.
  intros A join_choices join_depth fuel mh avoid inputs target analysis index
    use statics valuation Hmh Hsound Hinputs Hkinded Hagree Hfits Hfit_uses
    Hjoin Hat Hbottom Hknow Hbrought Hdefined Hsat_use Hsat_source
    [Hstatics [Hvalues Htags]].
  assert (Hsource_values :
            ∀ x : variable,
              knows (source inputs) x ->
              ∃ v : value, lookup x valuation = Some v).
  { intros x Hx. apply Hvalues. exact (Hknow x Hx). }
  destruct (model_join_with_guarantees_on_inputs A join_choices join_depth
              fuel mh avoid inputs target analysis Hmh Hinputs Hkinded Hagree
              Hfits Hfit_uses Hjoin) as [_ [_ [_ [_ [Hdescribes _]]]]].
  destruct (join_with_run_found join_choices join_depth fuel mh avoid inputs
              target analysis Hjoin)
    as [envs [Hcut [Hempty | [s3 [relations3 [kept [equations
          [relation_equations [definitions Hrun]]]]]]]]].
  { (* The use is not bottom, so there is an environment to join. *)
    exfalso.
    destruct (cut_for_joins_has (cut_after inputs) (numbered_uses inputs) envs
                Hcut (numbered_uses_distinct inputs) index use
                (proj2 (numbered_uses_in inputs index use) Hat) Hbottom)
      as [level [_ Hlookup]].
    destruct envs; [ discriminate Hlookup | discriminate Hempty ]. }
  pose proof Hrun
    as [s1 [s2 [relations2 [Hcut' [Haliases [Hdelayed [Hloop Hadds]]]]]]].
  change (Join_env.cut_for_joins (cut_after inputs) (numbered_uses inputs)
          = Some envs) in Hcut'.
  destruct (inputs_first_phases join_choices join_depth fuel avoid inputs envs
              s1 s2 s3 relations2 relations3 Hinputs Hkinded Hagree Hcut'
              Haliases Hdelayed Hloop)
    as (Htrue3 & Hrelations3 & Hgrows3 & Hstate3 & Hnonempty3 & Hscoped3 & HX
        & HR & Hnames_kept & Hmade & Huse3 & Hinvariant3 & Hkinded3
        & Hsymbols3).
  assert (Huse : Join_env.joined_env s3 index = Some use).
  { apply Huse3. split; [ exact Hat | exact Hbottom ]. }
  assert (Hempty : Keyed.is_empty envs = false).
  { pose proof Huse as Huse0. rewrite (proj1 Hgrows3) in Huse0.
    destruct envs; [ discriminate Huse0 | reflexivity ]. }
  pose proof (proj2 (proj2 Htrue3)) as Hsource3.
  destruct (join_with_replayed join_choices join_depth fuel mh avoid inputs
              target analysis envs s3 relations3 kept equations
              relation_equations definitions Hjoin Hrun Hempty)
    as [menv1 [target_env [Hadd1 [Hadd2 [Htarget [at_normal_mode
          [_ [Hdefinitions _]]]]]]]].
  (* A variable that the join has brought in is known to the target,
     and so, by the premise, to the use. *)
  assert (Himp_use : ∀ x : variable, is_imported s3 x -> knows use x).
  { pose proof (model_join_run_adds_types_that_fit_otherwise A join_choices
                  join_depth fuel avoid inputs envs s3 relations3 kept
                  equations relation_equations definitions Hinputs Hkinded
                  Hagree Hfits Hfit_uses Hrun) as Hrest.
    unfold model_join_defined in Hrest, Hadd1.
    set (menv_a :=
           Meet_env.with_names_to_avoid (Meet_env.create (source inputs))
             (Bindings_in_target_env.names_to_avoid (Join_env.bindings s3)))
      in *.
    set (menv0 :=
           variables_defined meet_env_functions menv_a
             (Bindings_in_target_env.imported_variables_in_order
                (Join_env.bindings s3)
              ++ kept)) in *.
    destruct (last_phase_kept _ (fuel_of_env fuel) (source inputs) s3
                relations3 mh menv_a menv1 target_env kept equations
                relation_equations definitions Htrue3 Hrelations3 Hnonempty3
                Hscoped3 Hstate3 Hinvariant3 Hkinded3 Hsymbols3 HX HR eq_refl
                Hfits Hadds Hrest Hmh Hadd1 Hadd2) as [_ [Hstep1 Hstep2]].
    fold menv0 in Hstep1.
    destruct (last_phase_adds_kept _ (fuel_of_env fuel) s3 relations3 kept
                equations relation_equations definitions Hadds)
      as [Hdistinct Hkept_in].
    assert (Hsource_a : Meet_env.typing_env menv_a = Join_env.source_env s3).
    { rewrite (proj2 (proj2 Htrue3)). reflexivity. }
    destruct (target_variables_defined s3 menv_a kept (proj1 Htrue3)
                Hsource_a Hfits Hkept_in Hdistinct) as [_ [Hmem0 _]].
    fold menv0 in Hmem0.
    intros x Himp. destruct (proj1 Htrue3) as [_ [_ [_ [_ Himports]]]].
    destruct (Himports x Himp) as [Hnot [index0 [use0 [Huse0 Hknows0]]]].
    apply (Hbrought x).
    - unfold knows. rewrite Htarget.
      apply (extends_knows menv1 target_env x (proj1 (proj1 Hstep2))).
      apply (extends_knows menv0 menv1 x (proj1 (proj1 Hstep1))).
      apply (proj1 (Hmem0 x)). right. left. exact Himp.
    - intros Hsource. apply Hnot. rewrite (proj2 (proj2 Htrue3)).
      exact Hsource.
    - exists index0, use0.
      destruct (proj1 (Huse3 index0 use0) Huse0) as [Hat0 Hbottom0].
      split; [ exact Hat0 | ]. split; [ exact Hbottom0 | exact Hknows0 ]. }
  destruct (target_valuation_extends s3 index use valuation (proj1 Htrue3)
              Huse) as [[use' [Huse' [Hagree_use Hdefs_tv]]] Hagree_source].
  rewrite Huse in Huse'. injection Huse' as <-.
  pose proof (scoped_aliases_not_made s3 (proj1 Htrue3) (proj2 Hscoped3))
    as Hnot_made.
  set (tv := target_valuation s3 index use valuation) in *.
  (* What the valuation of the target gives: to a variable of the
     source, to one brought in (the use knows it), and to one that the
     last phase defines. *)
  assert (Hsource_tv :
            ∀ x : variable,
              knows (Join_env.source_env s3) x ->
              ∃ v : value, lookup x tv = Some v).
  { intros x Hx. rewrite (Hagree_source x Hx). rewrite Hsource3 in Hx.
    exact (Hsource_values x Hx). }
  assert (Himp_tv :
            ∀ x : variable,
              is_imported s3 x -> ∃ v : value, lookup x tv = Some v).
  { intros x Himp. pose proof (Himp_use x Himp) as Hx.
    rewrite (Hagree_use x Hx). exact (Hvalues x Hx). }
  assert (Hkept_tv :
            ∀ x : variable,
              x ∈ map fst kept -> ∃ v : value, lookup x tv = Some v).
  { intros x Hkept. apply in_map_iff in Hkept.
    destruct Hkept as [[y k] [Heq Hin_kept]]. cbn [fst] in Heq. subst y.
    pose proof (kept_definitions _ (fuel_of_env fuel) s3 relations3 kept
                  equations relation_equations definitions x k Hnot_made Hadds
                  Hin_kept) as Hdef.
    destruct (last_phase_adds_kept _ (fuel_of_env fuel) s3 relations3 kept
                equations relation_equations definitions Hadds)
      as [_ Hkept_in].
    assert (Hex : is_existential s3 x).
    { apply is_bound_lookup. exists k.
      exact (in_order_lookup _ _ _ (Hkept_in _ Hin_kept)). }
    destruct (proj1 Htrue3) as [_ [Hnew [[_ [_ Hrecorded]] _]]].
    pose proof (Hrecorded x Hex) as Hbound_def.
    apply is_bound_lookup in Hbound_def.
    destruct Hbound_def as [[simples kind] Hlookup_def].
    destruct (Hdefined x simples kind) as [simple Hfind].
    { rewrite Hdefinitions, Hdef. exact Hlookup_def. }
    { rewrite <- Hsource3. exact (proj1 (Hnew x Hex)). }
    pose proof (proj2 (proj2 (proj2 (proj1 (proj2 Htrue3))))) as Hin_envs.
    destruct (Hin_envs x simples kind Hlookup_def index simple Hfind)
      as [use0 [Huse0 Hscope]].
    rewrite Huse in Huse0. injection Huse0 as <-.
    assert (Hvalue : ∃ v : value, eval_simple valuation simple = Some v).
    { destruct simple as [y | sym | c]; cbn [eval_simple].
      - apply Hvalues. apply Hscope. left. reflexivity.
      - eexists. reflexivity.
      - eexists. reflexivity. }
    destruct Hvalue as [v Hv]. exists v.
    exact (Hdefs_tv x simples kind simple v Hlookup_def Hfind Hv). }
  destruct (join_with_admits_use_on_runs A join_choices join_depth fuel mh
              avoid inputs target analysis envs s3 relations3 kept equations
              relation_equations definitions index use statics valuation Hmh
              Hsound Hinputs Hkinded Hagree Hfits Hjoin Hrun
              (model_join_run_adds_types_that_fit_otherwise A join_choices
                 join_depth fuel avoid inputs envs s3 relations3 kept
                 equations relation_equations definitions Hinputs Hkinded
                 Hagree Hfits Hfit_uses Hrun)
              Hat Hbottom Hstatics Hsat_use Hsat_source)
    as [valuation' [Hsat [Hfrom_use [Hfrom_source [Hdefs [Hdefs_normal
          Hgood]]]]]].
  - (* the blocks have tags *)
    intros simple v tag fields Hknown Heval Hblock.
    apply (Htags simple v tag fields); [ | exact Heval | exact Hblock ].
    intros x Hx. specialize (Hknown x Hx). unfold known_to in Hknown.
    apply orb_true_iff in Hknown. destruct Hknown as [H | H]; [ exact H | ].
    rewrite Hsource3 in H. exact (Hknow x H).
  - (* the aliases have values *)
    apply (aliases_have_values_of_values (source inputs) s3 index use
             valuation Htrue3 Huse).
    + intros x _ Hx. exact (Hvalues x Hx).
    + intros x Hx _. rewrite Hsource3 in Hx. exact (Hsource_values x Hx).
  - (* the variables that the relations are on have values *)
    intros r relation x v Hrecorded _.
    destruct (Hrelations3 r relation (Name_var x) Hrecorded)
      as [x' [Heq [Hx_target _]]].
    injection Heq as <-.
    destruct (in_target_cases s3 x Hx_target) as [Hsrc | [Hex | Himp]];
      [ exact (Hsource_tv x Hsrc) | | exact (Himp_tv x Himp) ].
    destruct (Aliases_of_existentials.aliases_of_existential_var
                (Join_env.aliases_of_existentials s3) x)
      as [ | alias aliases] eqn:Haliases_of.
    + (* no alias: the last phase defines the variable *)
      apply Hkept_tv.
      apply (related_kept _ (fuel_of_env fuel) s3 relations3 kept equations
               relation_equations definitions x Hnot_made Hadds Hex
               Haliases_of).
      unfold Join_env.in_inverse_relations. apply orb_true_iff. right.
      destruct Hrecorded as [recorded [Hlookup Hin]].
      apply existsb_exists. exists (r, recorded).
      split; [ apply (proj2 (in_compact _ _ _)); exact Hlookup | ].
      cbn [snd]. apply existsb_exists. exists (relation, Name_var x).
      split; [ exact Hin | ]. cbn [snd name_eqb]. apply Pos.eqb_refl.
    + (* an alias, which is a variable of the source or one brought
         in *)
      assert (Hin_alias :
                alias
                ∈ Aliases_of_existentials.aliases_of_existential_var
                    (Join_env.aliases_of_existentials s3) x).
      { rewrite Haliases_of. left. reflexivity. }
      destruct (proj1 (proj2 (proj2 (proj1 (proj2 Htrue3)))) x alias
                  Hin_alias) as [Halias_target [_ [Hsame _]]].
      assert (Halias_tv : ∃ w : value, lookup alias tv = Some w).
      { destruct (in_target_cases s3 alias Halias_target)
          as [Hsrc | [Hex' | Himp]];
          [ exact (Hsource_tv alias Hsrc)
          | exfalso; exact (Hnot_made x alias Hin_alias Hex')
          | exact (Himp_tv alias Himp) ]. }
      destruct Halias_tv as [w Hw]. exists w.
      exact (Hsame index use statics valuation w Huse Hsat_use Hw).
  - (* the names of the equations have values *)
    intros n ty Hin.
    destruct (last_phase_adds_on_variables _ (fuel_of_env fuel) s3 relations3
                kept equations relation_equations definitions Hadds n ty Hin)
      as [x ->].
    destruct (last_phase_adds_in_scope _ (fuel_of_env fuel) (source inputs) s3
                relations3 kept equations relation_equations definitions
                Htrue3 Hrelations3 Hnonempty3 (proj1 Hscoped3) Hnot_made
                Hadds) as [Hscope1 Hscope2].
    assert (Hfinal : in_final_target s3 kept x).
    { apply in_app_or in Hin. destruct Hin as [Hin | Hin].
      - apply (proj1 (Hscope1 _ _ Hin)). left. reflexivity.
      - apply (proj1 (Hscope2 _ _ Hin)). left. reflexivity. }
    change (∃ v : value, lookup x tv = Some v).
    destruct Hfinal as [Hsrc | [Himp | Hkept]];
      [ exact (Hsource_tv x Hsrc) | exact (Himp_tv x Himp)
        | exact (Hkept_tv x Hkept) ].
  - (* the run is admitted where the last phase starts: every
       variable that the environment knows there has a value, and
       every value is one that the use has *)
    destruct (last_phase_adds_kept _ (fuel_of_env fuel) s3 relations3 kept
                equations relation_equations definitions Hadds)
      as [Hdistinct Hkept_in].
    unfold model_join_defined.
    set (menv_a :=
           Meet_env.with_names_to_avoid (Meet_env.create (source inputs))
             (Bindings_in_target_env.names_to_avoid (Join_env.bindings s3))).
    assert (Hsource_a : Meet_env.typing_env menv_a = Join_env.source_env s3).
    { rewrite Hsource3. reflexivity. }
    destruct (target_variables_defined s3 menv_a kept (proj1 Htrue3)
                Hsource_a Hfits Hkept_in Hdistinct) as [_ [Hmem0 _]].
    split.
    + intros simple v tag fields _ Heval Hblock.
      destruct simple as [x | sym | c].
      * cbn [eval_simple] in Heval. unfold tv in Heval.
        rewrite lookup_target_valuation in Heval.
        destruct (value_of_definition s3 index valuation x) as [w | ]
          eqn:Hdefinition.
        -- injection Heval as ->. unfold value_of_definition in Hdefinition.
           destruct (lookup x (Join_env.definitions_of_existentials s3))
             as [[simples kind] | ] eqn:Hd; [ | discriminate ].
           destruct (Simples_in_joined_envs.find index simples)
             as [simple | ] eqn:Hfind; [ | discriminate ].
           pose proof (proj2 (proj2 (proj2 (proj1 (proj2 Htrue3)))))
             as Hin_envs.
           destruct (Hin_envs x simples kind Hd index simple Hfind)
             as [use0 [Huse0 Hscope]].
           rewrite Huse in Huse0. injection Huse0 as <-.
           apply (Htags simple v tag fields);
             [ | exact Hdefinition | exact Hblock ].
           intros y Hy. exact (Hscope y Hy).
        -- destruct (known_to s3 use x) eqn:Hknown_to; [ | discriminate ].
           apply (Htags (Var x) v tag fields); [ | exact Heval | exact Hblock ].
           intros y [<- | []]. unfold known_to in Hknown_to.
           apply orb_true_iff in Hknown_to.
           destruct Hknown_to as [H | H]; [ exact H | ].
           rewrite Hsource3 in H. exact (Hknow x H).
      * apply (Htags (Symbol sym) v tag fields);
          [ intros y [] | exact Heval | exact Hblock ].
      * apply (Htags (Const c) v tag fields);
          [ intros y [] | exact Heval | exact Hblock ].
    + intros x Hx. apply in_scope_in_terms_knows in Hx.
      apply (proj2 (Hmem0 x)) in Hx.
      destruct Hx as [Hsrc | [Himp | Hkept]];
        [ exact (Hsource_tv x Hsrc) | exact (Himp_tv x Himp)
          | exact (Hkept_tv x Hkept) ].
  - (* the witness *)
    exists valuation'. split; [ exact Hsat | ].
    split; [ exact Hfrom_use | ]. split; [ exact Hfrom_source | ].
    split; [ exact Hdefs | ]. split; [ exact Hdefs_normal | ].
    split; [ exact Hgood | ].
    intros x Hx.
    destruct (Typing_env.mem None (source inputs) (Name_var x)) eqn:Hmem.
    + destruct (Hsource_values x Hmem) as [v Hv]. exists v.
      rewrite (Hfrom_source x Hmem). exact Hv.
    + destruct Hx as [Hx | [Hx | Hx]].
      { unfold knows in Hx. rewrite Hmem in Hx. discriminate Hx. }
      { destruct (Hvalues x Hx) as [v Hv]. exists v.
        rewrite (Hfrom_use x Hx). exact Hv. }
      apply is_bound_lookup in Hx. destruct Hx as [[simples kind] Hlookup].
      destruct (Hdefined x simples kind Hlookup) as [simple Hfind].
      { unfold knows. rewrite Hmem. discriminate. }
      destruct (Hdescribes x simples kind index simple Hlookup Hfind)
        as [_ [id0 [use0 [Hnth0 [_ Hkind0]]]]].
      destruct Hat as [id Hnth]. rewrite Hnth in Hnth0.
      injection Hnth0 as _ <-.
      assert (Hvalue : ∃ v : value, eval_simple valuation simple = Some v).
      { destruct simple as [y | sym | c]; cbn [eval_simple].
        - apply Hvalues. exact (simple_of_kind_var_known use y kind Hkind0).
        - eexists. reflexivity.
        - eexists. reflexivity. }
      destruct Hvalue as [v Hv]. exists v.
      exact (Hdefs x simples kind simple v Hlookup Hfind Hv).
Qed.

Theorem join_on_runs_admits_on : join_on_runs_admits_on_statement.
Proof.
  intros A join_choices join_depth fuel mh avoid inputs target analysis index
    use Hmh Hsound Hinputs Hkinded Hagree Hfits Hfit_uses Hjoin Hat
    Hbottom Hknow Hbrought Hdefined statics valuation Hsat_use Hsat_source
    Hrun.
  destruct (join_on_runs_admits A join_choices join_depth fuel
              mh avoid inputs target analysis index use statics valuation Hmh
              Hsound Hinputs Hkinded Hagree Hfits Hfit_uses Hjoin Hat
              Hbottom Hknow Hbrought Hdefined Hsat_use Hsat_source Hrun)
    as [valuation' [H1 [H2 [H3 [H4 [H5 _]]]]]].
  exists valuation'. split; [ exact H1 | ]. split; [ exact H2 | ].
  split; [ exact H3 | ]. split; [ exact H4 | exact H5 ].
Qed.

(* ======================================================================== *)
(* The meets                                                                *)
(* ======================================================================== *)

Theorem guarded_meet_is_checked : guarded_meet_is_checked_statement.
Proof.
  intros join_depth fuel. unfold guarded_meet.
  apply where_answers_guard.
  exact (own_meet_answers_as_checked Join_env.repaired_choices
           repaired_choices join_depth fuel (fuel_of_meet fuel)).
Qed.

Theorem guarded_meet_has_contracts : guarded_meet_has_contracts_statement.
Proof.
  intros join_depth fuel.
  exact (own_meet_sound_where_checked_answers join_depth fuel
           (fuel_of_meet fuel)).
Qed.

(* ======================================================================== *)
(* The join of the uses and a meet that answers more                        *)
(* ======================================================================== *)

Theorem join_with_monotone : join_with_monotone_statement.
Proof.
  intros A join_choices join_depth fuel mh mh' avoid inputs result Hle.
  revert result.
  change
    (option_le
       (model_join_with join_choices join_depth fuel mh avoid inputs)
       (model_join_with join_choices join_depth fuel mh' avoid inputs)).
  unfold model_join_with, join_with, cut_and_n_way_join_with_analysis,
    Join_env.cut_and_n_way_join0,
    Join_env.define_or_eliminate_variables_and_add_equations.
  cbv zeta.
  pose proof
    (fun (env : Meet_env.t) (extension : env_extension) =>
       add_env_extension_mono mh mh' Hle env extension)
    as Hadd.
  repeat first [ mono_step | solve [ apply Hadd ] ].
Qed.

Theorem guarded_join_is_checked_join
  : guarded_join_is_checked_join_statement.
Proof.
  intros A join_choices join_depth fuel avoid inputs result.
  split; apply join_with_monotone;
    intros menv expanded1 expanded2 answer Hanswer.
  - rewrite <- guarded_meet_is_checked. exact Hanswer.
  - rewrite guarded_meet_is_checked. exact Hanswer.
Qed.

(* ======================================================================== *)
(* The model's own join                                                     *)
(* ======================================================================== *)

(* The guarded meet answers less than the model's own meet. *)
Lemma guarded_meet_le_own (join_depth : nat) (fuel : fuels) :
  meet_head_le (guarded_meet join_depth fuel) (own_meet join_depth fuel).
Proof.
  intros menv expanded1 expanded2 result Hguarded.
  unfold guarded_meet, where_answers in Hguarded.
  destruct (checked_meet join_depth fuel menv expanded1 expanded2);
    [ exact Hguarded | discriminate Hguarded ].
Qed.

Theorem own_join_answers : own_join_answers_statement.
Proof.
  intros A join_depth fuel avoid inputs target analysis Hjoin.
  exact (join_with_monotone A Join_env.repaired_choices join_depth fuel
           (guarded_meet join_depth fuel) (own_meet join_depth fuel) avoid
           inputs (target, analysis) (guarded_meet_le_own join_depth fuel)
           Hjoin).
Qed.

Theorem own_join_admits : own_join_admits_statement.
Proof.
  intros A join_depth fuel avoid inputs target analysis index use statics
    valuation Hinputs Hkinded Hagree Hfits Hfit_uses Hjoin Hat Hbottom Hknow
    Hbrought Hdefined Hsat_use Hsat_source Hrun.
  split.
  - exact (own_join_answers A join_depth fuel avoid inputs target analysis
             Hjoin).
  - destruct (guarded_meet_has_contracts join_depth fuel) as [Hmh Hsound].
    exact (join_on_runs_admits A Join_env.repaired_choices join_depth fuel
             (guarded_meet join_depth fuel) avoid inputs target analysis
             index use statics valuation Hmh Hsound Hinputs Hkinded Hagree
             Hfits Hfit_uses Hjoin Hat Hbottom Hknow Hbrought Hdefined
             Hsat_use Hsat_source Hrun).
Qed.

Theorem own_join_admits_on : own_join_admits_on_statement.
Proof.
  intros A join_depth fuel avoid inputs target analysis index use Hinputs
    Hkinded Hagree Hfits Hfit_uses Hjoin Hat Hbottom Hknow Hbrought Hdefined.
  split.
  - exact (own_join_answers A join_depth fuel avoid inputs target analysis
             Hjoin).
  - destruct (guarded_meet_has_contracts join_depth fuel) as [Hmh Hsound].
    exact (join_on_runs_admits_on A Join_env.repaired_choices join_depth
             fuel (guarded_meet join_depth fuel) avoid inputs target analysis
             index use Hmh Hsound Hinputs Hkinded Hagree Hfits Hfit_uses
             Hjoin Hat Hbottom Hknow Hbrought Hdefined).
Qed.
