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

(* The proof of the statement of FlambdaJoinLastPhaseCompletedSpec.v:
   the proof of [last_phase_satisfied] (FlambdaJoinMeetProofs.v) at the
   completed valuation, with the meet's statement as it is. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList OxCamlOption.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaContainerTypesSpec FlambdaContainerTypesProofs FlambdaSemanticsSpec
  FlambdaClosuresSpec
  FlambdaNameAbstractionSpec FlambdaNameAbstractionProofs.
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
  FlambdaTypeAliasKindsSpec
  FlambdaTypeAliasKindsProofs FlambdaJoinTypes
  FlambdaJoinTypesSpec FlambdaJoinTypesWithEnvSpec
  FlambdaJoinTypesWithEnvProofs FlambdaMeetGrammar FlambdaExpandHead
  FlambdaExpandHeadSpec FlambdaExpandHeadProofs FlambdaMeetEnv FlambdaMeet
  FlambdaMeetSpec FlambdaMeetStepsSpec FlambdaMeetStepsProofs
  FlambdaMeetEnvSpec FlambdaMeetEnvProofs FlambdaMeetScopesProofs
  FlambdaJoinMeet
  FlambdaJoinMeetSpec FlambdaMeetFuelSpec FlambdaMeetFuelProofs
  FlambdaMeetClosuresSpec FlambdaMeetClosuresProofs FlambdaMeetExamplesSpec
  FlambdaMeetExamplesProofs FlambdaEnvAliases FlambdaEnvAliasesSpec
  FlambdaEnvAliasesProofs FlambdaTypingEnvOperationsSpec
  FlambdaTypingEnvOperationsProofs FlambdaTypingEnvProofs
  FlambdaTypeMeaningProofs FlambdaJoinMeetProofs.
From OxCamlFlambda2Types Require Import FlambdaJoinLastPhaseCompletedSpec.
Import ListNotations.

Theorem last_phase_satisfied_completed :
  last_phase_satisfied_completed_statement.
Proof.
  intros tenv fuel source s relations mh menv menv1 target kept equations
    relation_equations definitions index use statics valuation Htrue
    Hrelations Hnonempty Hscoped Hstate Hinvariant Henvs Hsymbols HX HR
    Hsource Hfits Hnames Hadds defined menv0 Hrest Hmh Hsound Hadd1 Hadd2
    Huse Hstatics Hsat_source Hsat_use Htags Haliases Hscrutinees tv
    Hcompleted.
  destruct Hcompleted
    as [tv' [[Hsome [Hsame Hkinds_new]] [Htrue1 Htrue2]]].
  pose proof (proj1 Htrue) as Hvalid.
  (* The definitions hold in the valuation of the target. *)
  destruct (last_phase_adds_true tenv fuel source s relations kept equations
              relation_equations definitions Htrue Hstate Henvs Hrelations
              Hnonempty Hadds index use statics valuation Huse Hsat_use Htags
              Haliases Hscrutinees) as [_ [_ Hdefs_tv]].
  fold tv in Hdefs_tv.
  (* The extensions fit. *)
  destruct (last_phase_kept tenv fuel source s relations mh menv menv1 target
              kept equations relation_equations definitions Htrue Hrelations
              Hnonempty Hscoped Hstate Hinvariant Henvs Hsymbols HX HR Hsource
              Hfits Hadds Hrest Hmh Hadd1 Hadd2) as [Hkept0 [Hstep1 Hstep2]].
  fold defined menv0 in Hkept0, Hstep1.
  destruct (last_phase_names_known tenv fuel source s relations menv kept
              equations relation_equations definitions Htrue Hrelations
              Hnonempty Hscoped Hsource Hfits Hadds) as [_ Hknown].
  fold defined menv0 in Hknown.
  pose proof (last_phase_kinds_known tenv fuel source s relations menv kept
                equations relation_equations definitions Htrue Hrelations
                Hnonempty Hscoped Hstate Hinvariant Henvs Hsymbols HX HR
                Hsource Hfits Hadds) as Hkinds.
  cbv zeta in Hkinds. fold defined menv0 in Hkinds.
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
  (* The valuation of the target, and the one completed, have what the
     valuation given has on what the source knows. *)
  destruct (target_valuation_extends_at s index use valuation Hvalid Huse)
    as [_ Hagrees].
  rewrite (proj2 (proj2 Htrue)) in Hagrees. fold tv in Hagrees.
  assert (Hagrees' :
            ∀ x : variable,
              knows source x -> lookup x tv' = lookup x valuation).
  { intros x Hx. rewrite (Hsame x); [ exact (Hagrees x Hx) | ].
    unfold known_to. rewrite (proj2 (proj2 Htrue)).
    unfold knows in Hx. rewrite Hx. apply orb_true_r. }
  assert (Hsat_tv : typing_env_satisfied_strictly statics tv' source).
  { apply (satisfied_but_coincide (fun _ => False) statics valuation tv'
             source); [ | exact Hsat_source ].
    intros x Hx. symmetry. apply Hagrees'.
    apply mentions_known; [ | exact Hx ].
    rewrite <- Hsource. exact (proj1 Hfits). }
  (* The kinds of the values of the variables defined. *)
  destruct (last_phase_adds_kept tenv fuel s relations kept equations
              relation_equations definitions Hadds) as [Hdistinct Hkept].
  destruct Hvalid
    as [[_ [Hknown_avoided _]] [Hnew [[Hrecorded _] [_ Himports]]]].
  assert (Hkinds_tv :
            ∀ (x : variable) (k : flambda_kind) (v : value),
              (x, k) ∈ defined -> lookup x tv = Some v -> kind_of_value v = k).
  { intros x k v Hin Hv. apply in_app_or in Hin.
    destruct Hin as [Hin | Hin].
    - (* A variable brought in. *)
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
    - (* A variable made. *)
      exact (existential_value_kind s x k index use statics valuation v
               (proj1 Htrue) Hstate Henvs
               (in_order_lookup _ _ _ (Hkept _ Hin)) Huse Hsat_use Hv). }
  assert (Hsat0 :
            typing_env_satisfied_strictly statics tv'
              (Meet_env.typing_env menv0)).
  { apply variables_defined_satisfied.
    - rewrite Hsource. exact Hsat_tv.
    - intros x k v Hin Hv.
      destruct (lookup x tv) as [w | ] eqn:Htv.
      + rewrite (Hsome x w Htv) in Hv. injection Hv as <-.
        exact (Hkinds_tv x k w Hin Htv).
      + exact (Hkinds_new x k v Hin Htv Hv). }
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
  destruct (meet_env_add_env_extension_sound mh statics tv' menv0 menv1
              (Env_extension equations) Hmh Hsound (proj2 Hkept0)
              (proj1 Hext1) (proj2 Hext1) Hstatics Hsat0 Htrue1 Hadd1)
    as [valuation1 [Hfrom1 [Hsat1 _]]].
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
                lookup x tv' = lookup x valuation1).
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
    exact (proj1 (env_extension_satisfied_coincide statics tv' valuation1
                    (Env_extension relation_equations) Hcoincide) Htrue2). }
  destruct (meet_env_add_env_extension_sound mh statics valuation1 menv1
              target (Env_extension relation_equations) Hmh Hsound
              (proj2 (proj1 Hstep1)) (proj1 Hext2) (proj2 Hext2) Hstatics
              Hsat1 Hsatisfied2 Hadd2)
    as [valuation2 [Hfrom2 [Hsat2 _]]].
  (* The valuation: that one on what the target knows, the one given
     elsewhere. *)
  set (tenv2 := Meet_env.typing_env target) in *.
  exists (patched tenv2 valuation2 valuation).
  split; [ | split; [ | split ] ].
  - intros x Hx. rewrite lookup_patched.
    destruct (Typing_env.mem None tenv2 (Name_var x)) eqn:H2;
      [ | reflexivity ].
    assert (Hnames_x : among x (Meet_env.names_to_avoid menv0) = true).
    { destruct (target_variables_defined s menv kept (proj1 Htrue)
                  (eq_trans Hsource (eq_sym (proj2 (proj2 Htrue)))) Hfits
                  Hkept Hdistinct) as [_ [_ [_ Hnames0]]].
      fold defined menv0 in Hnames0. rewrite Hnames0. apply Hnames.
      exact (Hknown_avoided index use x Huse Hx). }
    destruct (Typing_env.mem None (Meet_env.typing_env menv0) (Name_var x))
      eqn:H0.
    + rewrite (Hfrom2 x (tenv_extends_mem _ _ _ Hextends1 H0)).
      rewrite (Hfrom1 x H0).
      rewrite (Hsame x); [ | unfold known_to; rewrite Hx; reflexivity ].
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
    rewrite H2, (Hfrom2 x H1), (Hfrom1 x H0). exact (Hagrees' x Hx).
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
    fold defined menv0 in Hmem0.
    pose proof (proj1 (Hmem0 x) Hfinal) as H0.
    pose proof (tenv_extends_mem _ _ _ Hextends1 H0) as H1.
    pose proof (tenv_extends_mem _ _ _
                  (meet_env_extends_tenv _ _ (proj1 (proj1 Hstep2))) H1)
      as H2.
    change (Typing_env.mem None tenv2 (Name_var x) = true) in H2.
    rewrite H2, (Hfrom2 x H1), (Hfrom1 x H0).
    exact (Hsome x v (Hdefs_tv x simples kind simple v Hx Hfind Hv)).
Qed.

Theorem last_phase_satisfied_valued : last_phase_satisfied_valued_statement.
Proof.
  intros tenv fuel source s relations mh menv menv1 target kept equations
    relation_equations definitions index use statics valuation Htrue
    Hrelations Hnonempty Hscoped Hstate Hinvariant Henvs Hsymbols HX HR
    Hsource Hfits Hnames Hadds defined menv0 Hrest Hmh Hsound Hadd1 Hadd2
    Huse Hstatics Hsat_source Hsat_use Htags Haliases Hscrutinees tv
    Hvalued.
  destruct (last_phase_adds_true tenv fuel source s relations kept equations
              relation_equations definitions Htrue Hstate Henvs Hrelations
              Hnonempty Hadds index use statics valuation Huse Hsat_use Htags
              Haliases Hscrutinees) as [Htrue1 [Htrue2 _]].
  fold tv in Htrue1, Htrue2.
  apply (last_phase_satisfied_completed tenv fuel source s relations mh menv
           menv1 target kept equations relation_equations definitions index
           use statics valuation Htrue Hrelations Hnonempty Hscoped Hstate
           Hinvariant Henvs Hsymbols HX HR Hsource Hfits Hnames Hadds Hrest
           Hmh Hsound Hadd1 Hadd2 Huse Hstatics Hsat_source Hsat_use Htags
           Haliases Hscrutinees).
  (* The completion is the valuation of the target itself. *)
  exists tv.
  split; [ split; [ | split ] | split ].
  - intros x v Hv. exact Hv.
  - intros x _. reflexivity.
  - intros x k v _ Hnone Hsome. unfold tv in Hsome. rewrite Hnone in Hsome.
    discriminate Hsome.
  - exact (equations_true_with_values statics tv equations Htrue1
             (fun n ty Hin => Hvalued n ty (in_or_app _ _ _ (or_introl Hin)))).
  - exact (equations_true_with_values statics tv relation_equations Htrue2
             (fun n ty Hin => Hvalued n ty (in_or_app _ _ _ (or_intror Hin)))).
Qed.
