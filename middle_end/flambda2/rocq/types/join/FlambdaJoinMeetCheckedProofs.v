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

(* The proofs of the statements of FlambdaJoinMeetCheckedSpec.v. This
   file needs no review. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList OxCamlOption.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaContainerTypesSpec FlambdaContainerTypesProofs FlambdaSemanticsSpec
  FlambdaClosuresSpec
  FlambdaNameAbstractionSpec FlambdaNameAbstractionProofs FlambdaRangeSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeGrammarProofs FlambdaTypeWellFormedSpec
  FlambdaTypeMeaningSpec FlambdaTypeEqualSpec FlambdaTypeEqualProofs
  FlambdaBindingTime FlambdaTypingEnv FlambdaTypingEnvSpec
  FlambdaTypingEnvInvariantSpec FlambdaTypingEnvInvariantProofs
  FlambdaTypingEnvKindedSpec FlambdaTypingEnvKindedProofs
  FlambdaTypingEnvRangeSpec FlambdaTypingEnvRangeProofs FlambdaJoinEnv
  FlambdaJoinSpec FlambdaJoinProofs FlambdaJoinEnvSpec FlambdaJoinEnvProofs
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
  FlambdaJoinMeetSpec FlambdaJoinMeetProofs FlambdaMeetFuelSpec
  FlambdaMeetFuelProofs
  FlambdaMeetClosuresSpec FlambdaMeetClosuresProofs FlambdaMeetExamplesSpec
  FlambdaMeetExamplesProofs FlambdaEnvAliases FlambdaEnvAliasesSpec
  FlambdaEnvAliasesProofs FlambdaTypingEnvOperationsSpec
  FlambdaTypingEnvOperationsProofs FlambdaTypingEnvProofs
  FlambdaTypeMeaningProofs FlambdaMeetKeepsSpec FlambdaJoinMeetFitsSpec
  FlambdaJoinMeetFitsProofs FlambdaJoinRepairSpec FlambdaJoinRepairProofs
  FlambdaMeetValidity FlambdaMeetRunsSpec FlambdaMeetRunsProofs
  FlambdaJoinMeetChecked FlambdaJoinMeetCheckedSpec.
Import ListNotations.

(* ======================================================================== *)
(* The predicate is handed on                                               *)
(* ======================================================================== *)

(* The tags are asked of fewer blocks where fewer variables are
   known. *)
Lemma blocks_have_tags_fewer (known known' : variable -> Prop)
    (statics : static_env) (valuation : env) :
  (∀ x : variable, known' x -> known x) ->
  blocks_have_tags known statics valuation ->
  blocks_have_tags known' statics valuation.
Proof.
  intros Hfewer Htags simple v tag fields Hknown.
  exact (Htags simple v tag fields (fun x Hx => Hfewer x (Hknown x Hx))).
Qed.

Lemma admitted_extended (statics : static_env) (tenv : Typing_env.t)
    (valuation valuation' : env) :
  typing_env_well_formed tenv = true ->
  extended_from tenv valuation valuation' ->
  satisfied_on run_admitted statics valuation tenv ->
  run_admitted statics valuation' tenv.
Proof.
  intros _ Hextended [_ [Htags Hbound]]. split.
  - intros simple v tag fields Hknown Heval Hblock.
    apply (Htags simple v tag fields Hknown); [ | exact Hblock ].
    destruct simple as [x | sym | c]; [ | exact Heval | exact Heval ].
    rewrite <- (eval_simple_extended tenv valuation valuation' (Var x)
                  Hextended (Hknown x (or_introl eq_refl))).
    exact Heval.
  - intros x Hx. destruct (Hbound x Hx) as [v Hv]. exists v.
    rewrite (Hextended x (in_scope_in_terms_knows tenv x Hx)). exact Hv.
Qed.

Lemma admitted_replace_equation (statics : static_env) (valuation : env)
    (tenv : Typing_env.t) (n : name) (ty : flambda_type) :
  satisfied_on run_admitted statics valuation tenv ->
  (∀ v : value,
     value_of_name valuation n = Some v ->
     type_satisfied statics valuation v ty) ->
  run_admitted statics valuation (Typing_env.replace_equation tenv n ty).
Proof.
  intros [_ [Htags Hbound]] _. split.
  - exact (blocks_have_tags_fewer _ _ statics valuation
             (replace_equation_no_new tenv n ty) Htags).
  - intros x Hx. apply Hbound.
    apply in_scope_in_terms_lookup in Hx.
    destruct Hx as (ty' & binding_time_and_mode & Hlookup & Hmode).
    apply in_scope_in_terms_lookup.
    pose proof (replace_equation_frame tenv n ty) as Hframe.
    cbv zeta in Hframe.
    destruct Hframe as (_ & _ & _ & _ & _ & _ & Hmin & _).
    rewrite Hmin in Hmode.
    destruct (name_eqb (Name_var x) n) eqn:Hn.
    + apply name_eqb_eq in Hn. subst n.
      rewrite replace_equation_lookup in Hlookup.
      destruct (Keyed.lookup name_eqb (Name_var x)
                  (Typing_env.names_to_types tenv))
        as [[ty0 binding_time_and_mode0] | ]; [ | discriminate Hlookup ].
      cbn in Hlookup. injection Hlookup as _ <-.
      exists ty0, binding_time_and_mode0.
      split; [ reflexivity | exact Hmode ].
    + rewrite replace_equation_lookup_other in Hlookup.
      * exists ty', binding_time_and_mode. split; assumption.
      * intros Heq. rewrite Heq, (proj2 (name_eqb_eq _ _) eq_refl) in Hn.
        discriminate Hn.
Qed.

Lemma admitted_add_alias (statics : static_env) (valuation : env)
    (tenv : Typing_env.t) (canonical_element1 canonical_element2 : simple)
    (result : Typing_env.add_alias_result) :
  satisfied_on run_admitted statics valuation tenv ->
  Typing_env.add_alias tenv canonical_element1 canonical_element2
  = Some (Ok result) ->
  eval_simple valuation canonical_element1
  = eval_simple valuation canonical_element2 ->
  run_admitted statics valuation (Typing_env.add_alias_result_t result).
Proof.
  intros [_ [Htags Hbound]] Hadd _.
  pose proof (add_alias_frame tenv canonical_element1 canonical_element2
                result Hadd) as Hframe.
  cbv zeta in Hframe.
  destruct Hframe as (_ & _ & _ & _ & Hnames & _ & Hmin & _).
  split.
  - exact (blocks_have_tags_fewer _ _ statics valuation
             (add_alias_no_new tenv canonical_element1 canonical_element2
                result Hadd)
             Htags).
  - intros x Hx. apply Hbound.
    unfold in_scope_in_terms, Typing_env.mem in *.
    rewrite Hnames, Hmin in Hx. exact Hx.
Qed.

Lemma admitted_increment_scope (statics : static_env) (valuation : env)
    (tenv : Typing_env.t) :
  satisfied_on run_admitted statics valuation tenv ->
  run_admitted statics valuation (Typing_env.increment_scope tenv).
Proof.
  intros [_ [Htags Hbound]]. split.
  - apply (blocks_have_tags_fewer (knows tenv)); [ | exact Htags ].
    intros x Hx. exact Hx.
  - intros x Hx. apply Hbound. exact Hx.
Qed.

Lemma admitted_add_variable_definition (statics : static_env)
    (valuation : env) (tenv : Typing_env.t) (x : variable)
    (k : flambda_kind) :
  satisfied_on run_admitted statics valuation tenv ->
  (∀ v : value,
     lookup x valuation = Some v ->
     kind_of_value v = k
     ∧ ∃ tenv0 : Typing_env.t,
         satisfied_on run_admitted statics valuation tenv0
         ∧ Typing_env.mem None tenv0 (Name_var x) = true) ->
  run_admitted statics valuation
    (Typing_env.add_variable_definition tenv x k Name_mode.in_types).
Proof.
  intros [_ [Htags Hbound]] Hvalue. split.
  - intros simple v tag fields Hknown Heval Hblock.
    destruct simple as [y | sym | c].
    + destruct (Pos.eq_dec y x) as [ -> | Hne ].
      * destruct (Hvalue v Heval) as (_ & tenv0 & [_ [Htags0 _]] & Hx0).
        apply (Htags0 (Var x) v tag fields); [ | exact Heval | exact Hblock ].
        intros z [ <- | [] ]. exact Hx0.
      * apply (Htags (Var y) v tag fields); [ | exact Heval | exact Hblock ].
        intros z [ <- | [] ].
        pose proof (Hknown y (or_introl eq_refl)) as Hy.
        unfold knows in *.
        rewrite (mem_add_variable_definition tenv x k Name_mode.in_types y
                   Hne) in Hy.
        exact Hy.
    + apply (Htags (Symbol sym) v tag fields); [ | exact Heval | exact Hblock ].
      intros z [].
    + apply (Htags (Const c) v tag fields); [ | exact Heval | exact Hblock ].
      intros z [].
  - intros y Hy. apply Hbound.
    unfold in_scope_in_terms, Typing_env.mem in *.
    rewrite add_variable_definition_names in Hy.
    rewrite keyed_lookup_cons in Hy.
    destruct (name_eqb (Name_var y) (Name_var x)); [ | exact Hy ].
    exfalso. revert Hy.
    unfold Binding_time.With_name_mode.scoped_name_mode. cbn.
    destruct (_ || _); discriminate.
Qed.

Theorem run_admitted_handed_on : run_admitted_handed_on_statement.
Proof.
  split; [ exact admitted_extended | ].
  split; [ exact admitted_replace_equation | ].
  split; [ exact admitted_add_alias | ].
  split; [ exact admitted_increment_scope | ].
  exact admitted_add_variable_definition.
Qed.

Theorem in_range_run_admitted : in_range_run_admitted_statement.
Proof.
  intros tenv statics valuation vars Hstatics Hrange Hbound Hagrees. split.
  - intros simple v tag fields _ Heval Hblock.
    exact (proj1 (proj2 (in_range_blocks_have_tags statics valuation simple v
                           tag fields Hstatics Hrange Heval Hblock))).
  - intros x Hx. destruct (Hbound x Hx) as [v Hv]. exists v.
    rewrite (Hagrees x Hx). exact Hv.
Qed.

(* ======================================================================== *)
(* The join that checks                                                     *)
(* ======================================================================== *)

Theorem checked_join_answers_as_model
  : checked_join_answers_as_model_statement.
Proof.
  intros join_choices join_depth fuel meet_head cut_after menv result tenv
    envs Hchecked.
  unfold checked_join_scoped_envs in Hchecked.
  destruct (model_join_scoped_envs join_choices join_depth fuel meet_head
              cut_after menv tenv envs) as [result0 | ];
    [ | discriminate Hchecked ].
  cbv beta iota in Hchecked.
  destruct (written_by_join join_choices join_depth fuel cut_after menv tenv
              envs) as [[joined written] | ]; [ | discriminate Hchecked ].
  cbv beta iota in Hchecked.
  destruct (written_passes joined written); [ | discriminate Hchecked ].
  exact Hchecked.
Qed.

(* ---------------------------------------------------------------------- *)
(* The last phase, where no variable is defined                            *)
(* ---------------------------------------------------------------------- *)

(* [last_phase_satisfied] (FlambdaJoinMeetProofs.v) again, for a last
   phase that defines no variable, on the runs of a predicate that is
   handed on: the meet of expanded types has its contract on those
   runs only, the valuation satisfies the source with the predicate,
   and the valuation answered satisfies the target with it. *)
Lemma checked_last_phase_satisfied (good : run_predicate)
    (Hhanded : handed_on good) (tenv : Typing_env.t) (fuel : nat)
    (source : Typing_env.t) (s : Join_env.t)
    (relations : Join_env.inverse_relations) (mh : meet_expanded_head)
    (menv menv1 target : Meet_env.t)
    (equations relation_equations : list (name * flambda_type))
    (definitions : finite_map (Simples_in_joined_envs.t * flambda_kind))
    (index : Index.t) (use : Typing_env.t) (statics : static_env)
    (valuation : env) :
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
  Bindings_in_target_env.imported_variables_in_order (Join_env.bindings s)
  = [] ->
  last_phase_adds tenv fuel s relations [] equations relation_equations
    definitions ->
  let menv0 :=
    variables_defined meet_env_functions menv
      (Bindings_in_target_env.imported_variables_in_order
         (Join_env.bindings s)
       ++ [])
  in
  types_fit_otherwise (Meet_env.typing_env menv0)
    (equations ++ relation_equations) ->
  meet_expanded_head_keeps mh ->
  meet_expanded_head_sound_on good mh ->
  Meet_env.add_env_extension menv0 (Env_extension equations) mh
  = Some menv1 ->
  Meet_env.add_env_extension menv1 (Env_extension relation_equations) mh
  = Some target ->
  Join_env.joined_env s index = Some use ->
  statics_valid statics ->
  satisfied_on good statics valuation source ->
  typing_env_satisfied_strictly statics valuation use ->
  tags_at s use statics valuation ->
  aliases_have_values s index use valuation ->
  relation_scrutinees_have_values s relations index use valuation ->
  let tv := target_valuation s index use valuation in
  (∀ (n : name) (ty : flambda_type),
     (n, ty) ∈ equations ++ relation_equations ->
     ∃ v : value, value_of_name tv n = Some v) ->
  ∃ valuation' : env,
    extended_from use valuation valuation'
    ∧ satisfied_on good statics valuation' (Meet_env.typing_env target)
    ∧ keeps_equations_valued source (Meet_env.typing_env target) valuation
        valuation'.
Proof.
  intros Htrue Hrelations Hnonempty Hscoped Hstate Hinvariant Henvs Hsymbols
    HX HR Hsource Hfits Hnames Himported Hadds menv0 Hrest Hmh Hsound Hadd1
    Hadd2 Huse Hstatics Hsat_source Hsat_use Htags Haliases Hscrutinees tv
    Hvalued.
  assert (Hmenv0 : menv0 = menv).
  { unfold menv0. rewrite Himported. reflexivity. }
  pose proof (proj1 Htrue) as Hvalid.
  (* The equations are true. *)
  destruct (last_phase_adds_true tenv fuel source s relations [] equations
              relation_equations definitions Htrue Hstate Henvs Hrelations
              Hnonempty Hadds index use statics valuation Huse Hsat_use Htags
              Haliases Hscrutinees) as [Htrue1 [Htrue2 _]].
  fold tv in Htrue1, Htrue2.
  (* The extensions fit. *)
  destruct (last_phase_kept tenv fuel source s relations mh menv menv1 target
              [] equations relation_equations definitions Htrue Hrelations
              Hnonempty Hscoped Hstate Hinvariant Henvs Hsymbols HX HR Hsource
              Hfits Hadds Hrest Hmh Hadd1 Hadd2) as [Hkept0 [Hstep1 Hstep2]].
  fold menv0 in Hkept0, Hstep1.
  destruct (last_phase_names_known tenv fuel source s relations menv []
              equations relation_equations definitions Htrue Hrelations
              Hnonempty Hscoped Hsource Hfits Hadds) as [_ Hknown].
  fold menv0 in Hknown.
  pose proof (last_phase_kinds_known tenv fuel source s relations menv []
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
  (* The valuation of the target satisfies the source, with the
     predicate. *)
  destruct (target_valuation_extends_at s index use valuation Hvalid Huse)
    as [_ Hagrees].
  rewrite (proj2 (proj2 Htrue)) in Hagrees. fold tv in Hagrees.
  assert (Hsat0 : satisfied_on good statics tv (Meet_env.typing_env menv0)).
  { rewrite Hmenv0, Hsource.
    apply (on_extended good Hhanded statics source valuation tv);
      [ | | exact Hsat_source ].
    - rewrite <- Hsource. exact (proj1 (proj1 Hfits)).
    - intros x Hx. exact (Hagrees x Hx). }
  destruct Hvalid as [[_ [Hknown_avoided _]] _].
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
  destruct (add_env_extension_on good mh statics tv menv0 menv1
              (Env_extension equations) Hhanded Hmh Hsound (proj2 Hkept0)
              (proj1 Hext1) (proj2 Hext1) Hstatics Hsat0
              (equations_true_with_values statics tv equations Htrue1
                 (fun n ty Hin =>
                    Hvalued n ty (in_or_app _ _ _ (or_introl Hin))))
              Hadd1)
    as [valuation1 [Hfrom1 [Hsat1 Hvalued1]]].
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
  destruct (add_env_extension_on good mh statics valuation1 menv1 target
              (Env_extension relation_equations) Hhanded Hmh Hsound
              (proj2 (proj1 Hstep1)) (proj1 Hext2) (proj2 Hext2) Hstatics
              Hsat1 Hsatisfied2 Hadd2)
    as [valuation2 [Hfrom2 [Hsat2 Hvalued2]]].
  (* The valuation: that one on what the target knows, the one given
     elsewhere. *)
  set (tenv2 := Meet_env.typing_env target) in *.
  exists (patched tenv2 valuation2 valuation).
  split; [ | split ].
  - intros x Hx. rewrite lookup_patched.
    destruct (Typing_env.mem None tenv2 (Name_var x)) eqn:H2;
      [ | reflexivity ].
    assert (Hnames_x : among x (Meet_env.names_to_avoid menv0) = true).
    { rewrite Hmenv0. apply Hnames.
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
  - apply (on_extended good Hhanded statics tenv2 valuation2
             (patched tenv2 valuation2 valuation));
      [ | | exact Hsat2 ].
    + exact (proj1 (proj1 (proj2 (proj1 Hstep2)))).
    + intros x Hx. rewrite lookup_patched, Hx. reflexivity.
  - (* The equations are on names that have values. *)
    intros cut_after Hcut.
    apply (equations_valued_extended tenv2 cut_after valuation2);
      [ exact (proj1 (proj2 (proj1 Hstep2))) | | ].
    { intros x Hx. rewrite lookup_patched, Hx. reflexivity. }
    apply Hvalued2. apply Hvalued1.
    rewrite Hmenv0, Hsource.
    apply (equations_valued_extended source cut_after valuation tv);
      [ rewrite <- Hsource; exact (proj1 Hfits) | | exact Hcut ].
    intros x Hx. exact (Hagrees x Hx).
Qed.

(* ---------------------------------------------------------------------- *)
(* What the check gives                                                    *)
(* ---------------------------------------------------------------------- *)

(* An environment given that is not bottom is joined, at some index. *)
Lemma joined_at_some_index (cut_after : Scope.t)
    (scoped_envs : list Typing_env.t) (joined : Joined_envs.t)
    (scoped_env : Typing_env.t) :
  Join_env.cut_for_joins cut_after (Index.number scoped_envs) = Some joined ->
  scoped_env ∈ scoped_envs ->
  Typing_env.is_bottom scoped_env = false ->
  ∃ (index : Index.t) (equations : Keyed.finite_map name flambda_type),
    Keyed.lookup Index.equal index joined = Some (scoped_env, equations).
Proof.
  intros Hcut Hin Hbottom.
  destruct (In_nth_error scoped_envs scoped_env Hin) as [index Hnth].
  destruct (cut_for_joins_has cut_after (Index.number scoped_envs) joined Hcut
              (combine_seq_distinct scoped_envs 0) index scoped_env
              (proj2 (number_in scoped_envs index scoped_env) Hnth) Hbottom)
    as [level [_ Hlookup]].
  exists index, (Typing_env_level.equations level). exact Hlookup.
Qed.

(* A name of an extension that passes the check has an equation in
   the level of every environment joined. *)
Lemma passes_everywhere (joined : Joined_envs.t)
    (equations : list (name * flambda_type)) (n : name) (ty : flambda_type) :
  extension_everywhere joined (Env_extension equations) = true ->
  (n, ty) ∈ equations ->
  ∀ (index : Index.t) (use : Typing_env.t)
    (level_equations : Keyed.finite_map name flambda_type),
    Keyed.lookup Index.equal index joined = Some (use, level_equations) ->
    Keyed.is_bound name_eqb n level_equations = true.
Proof.
  intros Hall Hin index use level_equations Hlookup.
  cbn [extension_everywhere] in Hall. rewrite forallb_forall in Hall.
  pose proof (Hall (n, ty) Hin) as Hn. cbn [fst] in Hn.
  unfold equation_everywhere in Hn. rewrite forallb_forall in Hn.
  exact (Hn (index, (use, level_equations))
           (keyed_lookup_in Index.equal index_equal_decides _ _ _ Hlookup)).
Qed.

(* ---------------------------------------------------------------------- *)
(* The contract of the join that checks, on the runs admitted              *)
(* ---------------------------------------------------------------------- *)

Theorem checked_join_sound_on : checked_join_sound_on_statement.
Proof.
  intros join_depth fuel mh initial_env result scoped_envs initial_tenv Hsound
    Hmh Hfits Hscoped Hagree Hchecked.
  pose proof (checked_join_answers_as_model _ _ _ _ _ _ _ _ _ Hchecked)
    as Hjoin.
  split;
    [ | exact (model_join_scoped_envs_keeps_outright Join_env.repaired_choices
                 join_depth fuel mh initial_env result scoped_envs Hmh Hfits
                 Hscoped Hagree Hjoin) ].
  intros scoped_env statics valuation Hin Hstatics Hsat_initial Hsat_use
    Hvalued_use.
  assert (Hbottom : Typing_env.is_bottom scoped_env = false).
  { exact (proj1 (proj1 Hsat_use)). }
  (* What the check read. *)
  unfold checked_join_scoped_envs in Hchecked. rewrite Hjoin in Hchecked.
  cbv beta iota in Hchecked.
  destruct (written_by_join Join_env.repaired_choices join_depth fuel
              (Typing_env.current_scope initial_tenv) initial_env initial_tenv
              scoped_envs) as [[joined written] | ] eqn:Hwritten;
    [ | discriminate Hchecked ].
  cbv beta iota in Hchecked.
  destruct (written_passes joined written) eqn:Hpasses;
    [ | discriminate Hchecked ].
  clear Hchecked.
  unfold written_by_join in Hwritten.
  destruct (Join_env.cut_for_joins (Typing_env.current_scope initial_tenv)
              (Index.number scoped_envs)) as [envs | ] eqn:Hcut;
    [ | discriminate Hwritten ].
  cbv beta iota zeta in Hwritten.
  set (p := join_parameters join_depth) in *.
  set (jt := model_join_of_types join_depth fuel) in *.
  set (avoid :=
         Meet_env.names_to_avoid initial_env
         ++ Join_env.variables_of_env initial_tenv
         ++ flat_map Join_env.variables_of_env scoped_envs) in *.
  destruct (Join_env.cut_and_n_way_join0 (recording initial_tenv) p
              (fuel_of_env fuel) Join_env.repaired_choices jt tt avoid
              nothing_recorded initial_tenv envs)
    as [[[written0 definitions0] names0] | ] eqn:Hrecorded;
    [ | discriminate Hwritten ].
  cbv beta iota in Hwritten. injection Hwritten as <- <-.
  (* The environment of the run is joined. *)
  destruct (joined_at_some_index _ scoped_envs envs scoped_env Hcut Hin
              Hbottom) as [index [level_equations Hlookup]].
  assert (Hempty : Keyed.is_empty envs = false).
  { destruct envs; [ discriminate Hlookup | reflexivity ]. }
  (* The run of the join in the environment of the meet. *)
  unfold model_join_scoped_envs, Join_env.cut_and_n_way_join in Hjoin.
  cbv zeta in Hjoin. fold initial_tenv in Hjoin. rewrite Hcut in Hjoin.
  cbn [Join_env.names_to_avoid meet_env_functions] in Hjoin.
  fold avoid p jt in Hjoin.
  destruct (Join_env.cut_and_n_way_join0 meet_env_functions p
              (fuel_of_env fuel) Join_env.repaired_choices jt mh avoid
              initial_env initial_tenv envs)
    as [[[target definitions] names] | ] eqn:Hjoin0; [ | discriminate Hjoin ].
  injection Hjoin as <-.
  destruct (cut_and_n_way_join0_replayed Meet_env.t meet_expanded_head
              meet_env_functions p (fuel_of_env fuel)
              Join_env.repaired_choices jt mh avoid initial_env target
              initial_tenv envs definitions names Hempty Hjoin0)
    as [s1 [s2 [s3 [relations2 [relations3 [kept [equations
          [relation_equations [menv1 [Haliases [Hdelayed [Hloop [Hnames
            [Hadds [Hadd1 Hadd2]]]]]]]]]]]]]]].
  (* The run that only writes down. *)
  destruct (cut_and_n_way_join0_replayed recorded unit
              (recording initial_tenv) p (fuel_of_env fuel)
              Join_env.repaired_choices jt tt avoid nothing_recorded written0
              initial_tenv envs definitions0 names0 Hempty Hrecorded)
    as [s1' [s2' [s3' [relations2' [relations3' [kept' [equations'
          [relation_equations' [written1 [Haliases' [Hdelayed' [Hloop'
            [Hnames' [Hadds' [Hadd1' Hadd2']]]]]]]]]]]]]]].
  set (s0 :=
         Join_env.create envs
           (Bindings_in_target_env.from_source_env avoid initial_tenv)) in *.
  rewrite Haliases in Haliases'. injection Haliases' as <-.
  rewrite Hdelayed in Hdelayed'. injection Hdelayed' as <- <-.
  rewrite Hloop in Hloop'. injection Hloop' as <- <-.
  subst names names0.
  (* It wrote down no variable, and two extensions whose names have an
     equation in every level. *)
  rewrite recording_defined in Hadd1'. cbn in Hadd1'.
  injection Hadd1' as <-. cbn in Hadd2'. injection Hadd2' as <-.
  unfold written_passes in Hpasses.
  cbn [recorded_variables recorded_extensions] in Hpasses.
  destruct (Bindings_in_target_env.imported_variables_in_order
              (Join_env.bindings s3)
            ++ kept') eqn:Hvars; [ | discriminate Hpasses ].
  apply app_eq_nil in Hvars. destruct Hvars as [Himported ->].
  cbn [forallb] in Hpasses. apply andb_true_iff in Hpasses.
  destruct Hpasses as [Hall1 Hall2]. apply andb_true_iff in Hall2.
  destruct Hall2 as [Hall2 _].
  (* The two runs add the same. *)
  cbn [Join_env.with_names_to_avoid Join_env.add_env_extension
         Join_env.current_typing_env meet_env_functions recording] in Hadds,
    Hadds', Hadd1, Hadd2.
  set (menv :=
         Meet_env.with_names_to_avoid initial_env
           (Bindings_in_target_env.names_to_avoid (Join_env.bindings s3)))
    in *.
  assert (Hadds0 :
            last_phase_adds initial_tenv (fuel_of_env fuel) s3 relations3 kept
              equations relation_equations definitions).
  { pose proof Hadds as Hadds0. rewrite Himported in Hadds0. exact Hadds0. }
  destruct (last_phase_adds_functional _ _ _ _ _ _ _ _ _ _ _ _ Hadds' Hadds0)
    as (-> & -> & -> & ->).
  clear Hadds0.
  (* The first phases. *)
  destruct (scoped_envs_first_phases Join_env.repaired_choices join_depth fuel
              initial_env scoped_envs envs s1 s2 s3 relations2 relations3
              Hfits Hscoped Hcut Haliases Hdelayed Hloop)
    as (Htrue3 & Hrelations3 & Hgrows3 & Hstate3 & Hnonempty3 & Hscoped3 & HX
        & HR & Hnames_kept & Hmade & Hjoined & Hinvariant3 & Hkinded3
        & Hsymbols3).
  assert (Hkeeps_envs : join_of_types_keeps_envs jt).
  { exact (n_way_join_keeps_envs p (fuel_of_env fuel) (fuel_of_types fuel)
             expand_head_for_join reduce_head_of_kind_naked_immediate type_eqb
             block_shape_eqb). }
  assert (Henvs3 : Join_env.joined_envs s3 = envs).
  { pose proof Haliases as Haliases0.
    unfold Join_env.join_aliases_into_bindings in Haliases0.
    pose proof (join_aliases_same_envs p (fuel_of_env fuel) envs _ _ s0 s1
                  Haliases0) as H1.
    pose proof (delayed_equations_same_envs jt Join_env.repaired_choices
                  Hkeeps_envs _ _ _ _ _ _ Hdelayed) as H2.
    pose proof (loop_same_envs jt Join_env.repaired_choices Hkeeps_envs p _ _
                  _ _ _ _ _ Hloop) as H3.
    rewrite H3, H2, H1. reflexivity. }
  assert (Huse : Join_env.joined_env s3 index = Some scoped_env).
  { apply joined_env_lookup. exists level_equations. rewrite Henvs3.
    exact Hlookup. }
  assert (Hsource3 : Join_env.source_env s3 = initial_tenv).
  { exact (proj2 (proj2 Htrue3)). }
  (* The conditions on the run. *)
  assert (Htags : tags_at s3 scoped_env statics valuation).
  { apply (blocks_have_tags_fewer (knows scoped_env));
      [ | exact (proj1 (proj2 Hsat_use)) ].
    intros x Hx. unfold known_to in Hx. apply orb_true_iff in Hx.
    destruct Hx as [Hx | Hx]; [ exact Hx | ].
    rewrite Hsource3 in Hx.
    exact (proj1 (proj2 (Hscoped scoped_env Hin)) (Name_var x) Hx). }
  assert (Hjoined_v : joined_have_values s3 valuation).
  { apply (equations_valued_joined_have_values
             (Typing_env.current_scope initial_tenv) scoped_envs s3 index
             scoped_env valuation);
      [ rewrite Henvs3; exact Hcut | exact Huse | exact Hvalued_use ]. }
  assert (Himported_v : imported_have_values s3 scoped_env valuation).
  { intros x Hx _. exfalso.
    pose proof (proj2 (in_order_keys _ x) Hx) as Hx_in.
    change (x
            ∈ map fst
                (Bindings_in_target_env.imported_variables_in_order
                   (Join_env.bindings s3))) in Hx_in.
    rewrite Himported in Hx_in. destruct Hx_in. }
  pose proof (aliases_have_values_of_values initial_tenv s3 index scoped_env
                valuation Htrue3 Huse Himported_v Hjoined_v) as Haliases_v.
  pose proof (repaired_scrutinees_have_values join_depth p (fuel_of_env fuel)
                jt s1 s2 s3 _ _ relations2 relations3 index scoped_env statics
                valuation (model_join_of_types_keeps_definitions join_depth
                             fuel)
                Hdelayed Hloop Huse (proj1 Hsat_use) (proj2 (proj2 Hsat_use)))
    as Hscrutinees.
  destruct (target_valuation_extends_at s3 index scoped_env valuation
              (proj1 Htrue3) Huse) as [_ Hagrees].
  rewrite Hsource3 in Hagrees.
  destruct (last_phase_names_known _ (fuel_of_env fuel) initial_tenv s3
              relations3 menv [] equations' relation_equations' definitions0
              Htrue3 Hrelations3 Hnonempty3 Hscoped3 eq_refl Hfits Hadds)
    as [_ Hknown].
  assert (Hvalued_names :
            ∀ (n : name) (ty : flambda_type),
              (n, ty) ∈ equations' ++ relation_equations' ->
              ∃ v : value,
                value_of_name
                  (target_valuation s3 index scoped_env valuation) n
                = Some v).
  { intros n ty Hin_n.
    destruct (last_phase_adds_on_variables _ _ _ _ _ _ _ _ Hadds n ty Hin_n)
      as [x ->].
    assert (Hknows : knows initial_tenv x).
    { destruct (Hknown (Name_var x) ty Hin_n) as [Hx _].
      rewrite Himported in Hx. exact Hx. }
    assert (Heverywhere : joined_everywhere s3 x).
    { intros index' use' equations0 Hlookup'. rewrite Henvs3 in Hlookup'.
      apply in_app_or in Hin_n. destruct Hin_n as [Hin_n | Hin_n].
      - exact (passes_everywhere envs equations' (Name_var x) ty Hall1 Hin_n
                 index' use' equations0 Hlookup').
      - exact (passes_everywhere envs relation_equations' (Name_var x) ty
                 Hall2 Hin_n index' use' equations0 Hlookup'). }
    assert (Hknows3 : knows (Join_env.source_env s3) x).
    { rewrite Hsource3. exact Hknows. }
    destruct (Hjoined_v x Hknows3 Heverywhere) as [v Hv]. exists v.
    change (lookup x (target_valuation s3 index scoped_env valuation)
            = Some v).
    rewrite (Hagrees x Hknows). exact Hv. }
  exact (checked_last_phase_satisfied run_admitted run_admitted_handed_on _
           (fuel_of_env fuel) initial_tenv s3 relations3 mh menv menv1 target
           equations' relation_equations' definitions0 index scoped_env
           statics valuation Htrue3 Hrelations3 Hnonempty3 Hscoped3 Hstate3
           Hinvariant3 Hkinded3 Hsymbols3 HX HR eq_refl Hfits
           (fun x Hx => proj2 (among_In _ _) Hx) Himported Hadds
           (model_join_adds_types_that_fit_otherwise Join_env.repaired_choices
              join_depth fuel initial_env scoped_envs envs s1 s2 s3 relations2
              relations3 _ [] equations' relation_equations' definitions0
              Hfits Hscoped Hagree Hcut Haliases Hdelayed Hloop Hadds)
           Hmh Hsound Hadd1 Hadd2 Huse Hstatics Hsat_initial (proj1 Hsat_use)
           Htags Haliases_v Hscrutinees Hvalued_names).
Qed.

(* ======================================================================== *)
(* The meet made with it                                                    *)
(* ======================================================================== *)

Theorem meet_with_checked_join_sound_on
  : meet_with_checked_join_sound_on_statement.
Proof.
  intros join_depth fuel meet_fuel join.
  exact (meet_to_prove_sound_on run_admitted join meet_fuel
           run_admitted_handed_on (checked_join_sound_on join_depth fuel)).
Qed.
