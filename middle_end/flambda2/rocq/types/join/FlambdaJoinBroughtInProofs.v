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


(* The proofs of the statements of FlambdaJoinBroughtInSpec.v. This
   file needs no review.

   The three main proofs are those of the statements of
   FlambdaJoinInTermsSpec.v that they follow
   (FlambdaJoinInTermsProofs.v), with the two premises at the use in
   the place of the premise on all the uses: where that proof says
   that no variable is brought in, this one says that the use knows
   the variable, so that the valuation of the target gives it the
   value that the use gives it. *)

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
  FlambdaJoinInTermsSpec FlambdaJoinInTermsProofs FlambdaJoinBroughtInSpec.
Import ListNotations.

(* ======================================================================== *)
(* The two premises                                                         *)
(* ======================================================================== *)

Theorem uses_know_the_source_gives : uses_know_the_source_gives_statement.
Proof.
  intros A inputs target index use Hknow Hat. split.
  - intros x Hx. exact (proj2 (Hknow index use x Hat) Hx).
  - intros x _ Hnot [index0 [use0 [Hat0 [_ Hknows0]]]].
    exfalso. apply Hnot. exact (proj1 (Hknow index0 use0 x Hat0) Hknows0).
Qed.

(* An environment of a meet that extends another knows the variables
   that the other knows. *)
Lemma extends_knows (menv menv' : Meet_env.t) (x : variable) :
  meet_env_extends menv menv' ->
  Typing_env.mem None (Meet_env.typing_env menv) (Name_var x) = true ->
  Typing_env.mem None (Meet_env.typing_env menv') (Name_var x) = true.
Proof.
  intros (_ & _ & _ & _ & _ & _ & _ & Hnames).
  exact (keeps_names_mem _ _ x Hnames).
Qed.

(* ======================================================================== *)
(* The sixth part                                                           *)
(* ======================================================================== *)

Theorem join_with_admits_brought_in
  : join_with_admits_brought_in_statement.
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
  destruct (model_join_with_admits_use_outright A join_choices join_depth fuel
              mh avoid inputs target analysis envs s3 relations3 kept
              equations relation_equations definitions index use statics
              valuation Hmh Hsound Hinputs Hkinded Hagree Hfits Hfit_uses
              Hjoin Hrun Hat Hbottom Hstatics Hsat_use Hsat_source)
    as [valuation' [Hsat [Hfrom_use [Hfrom_source [Hdefs Hdefs_normal]]]]].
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
  - (* the witness *)
    exists valuation'. split; [ exact Hsat | ].
    split; [ exact Hfrom_use | ]. split; [ exact Hfrom_source | ].
    split; [ exact Hdefs | ]. split; [ exact Hdefs_normal | ].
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

Theorem join_with_admits_brought_in_on
  : join_with_admits_brought_in_on_statement.
Proof.
  intros A join_choices join_depth fuel mh avoid inputs target analysis index
    use Hmh Hsound Hinputs Hkinded Hagree Hfits Hfit_uses Hjoin Hat
    Hbottom Hknow Hbrought Hdefined statics valuation Hsat_use Hsat_source
    Hrun.
  destruct (join_with_admits_brought_in A join_choices join_depth fuel
              mh avoid inputs target analysis index use statics valuation Hmh
              Hsound Hinputs Hkinded Hagree Hfits Hfit_uses Hjoin Hat
              Hbottom Hknow Hbrought Hdefined Hsat_use Hsat_source Hrun)
    as [valuation' [H1 [H2 [H3 [H4 [H5 _]]]]]].
  exists valuation'. split; [ exact H1 | ]. split; [ exact H2 | ].
  split; [ exact H3 | ]. split; [ exact H4 | exact H5 ].
Qed.

Theorem join_with_brought_in_machine
  : join_with_brought_in_machine_statement.
Proof.
  intros A join_choices join_depth fuel mh avoid inputs target analysis index
    use statics vars valuation Hmh Hsound Hinputs Hkinded Hagree Hfits
    Hfit_uses Hterms Hjoin Hat Hbottom Hknow Hbrought Hdefined Hbound
    Hsat_use Hsat_source Hagrees Hrun.
  destruct (model_join_with_guarantees_on_inputs A join_choices join_depth
              fuel mh avoid inputs target analysis Hmh Hinputs Hkinded Hagree
              Hfits Hfit_uses Hjoin)
    as [_ [Hkeeps [Hintroduces _]]].
  assert (Hscope :
            ∀ x : variable,
              in_scope_in_terms target x -> in_scope_in_terms use x).
  { intros x Hscope. apply (Hterms index use x Hat).
    destruct (Typing_env.mem None (source inputs) (Name_var x)) eqn:Hknown.
    - exact (in_scope_in_terms_kept _ _ x Hkeeps Hknown Hscope).
    - destruct (Hintroduces x (in_scope_in_terms_knows _ _ Hscope))
        as [Hnot_in_scope _].
      + unfold knows. rewrite Hknown. discriminate.
      + contradiction. }
  destruct (join_with_admits_brought_in A join_choices join_depth fuel
              mh avoid inputs target analysis index use statics valuation Hmh
              Hsound Hinputs Hkinded Hagree Hfits Hfit_uses Hjoin Hat
              Hbottom Hknow Hbrought Hdefined Hsat_use Hsat_source Hrun)
    as [valuation' [Hsat [Hfrom_use [_ [_ [_ Hvalues]]]]]].
  split.
  { intros x Hx. apply Hbound. apply Hscope. exact Hx. }
  exists valuation'. split; [ exact Hsat | ]. split.
  { intros x Hx. specialize (Hscope x Hx).
    rewrite (Hfrom_use x (in_scope_in_terms_knows _ _ Hscope)).
    exact (Hagrees x Hscope). }
  split; [ exact Hfrom_use | exact Hvalues ].
Qed.
