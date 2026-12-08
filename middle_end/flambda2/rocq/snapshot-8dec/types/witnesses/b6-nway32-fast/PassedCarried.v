(* The law of what is passed over, for a meet of which every answer
   has [passed_carried]: one premise in the place of a steady meet.

   [passed_carried] (PassedOverMeet.v) is the relation of a call that
   keeps the invariant [defined_known], the classes of the aliases and
   what is passed over. A call that defines a variable has it; such a
   call is not steady. The Model file of the witness proves the law of
   what is passed over ([law_call_keeps_passed_over]) from
   [passed_at_every_fuel], which asks that every answer of the meet of
   expanded types is steady. The model's meet with its n-way join
   inside is not steady: that join makes variables.

   This file proves the law from less. THE PREMISE is, for a join
   inside the meet, choices and a fuel:
     meet_in passed_carried (Meet.meet_expanded_head join choices fuel)
   Every answer of the meet of expanded types has [passed_carried]
   from the environment given.

   - [call_keeps_passed_over_where_carried]: under the premise, the
     model's library with that join, those choices and that fuel has
     [law_call_keeps_passed_over], for every type of identifiers of
     uses, test for recovering relations, depth and fuel of the join at
     a join point, and width.
   - [n_way_call_keeps_passed_over_where_carried]: the case of the
     model's n-way join inside the meet ([n_way_functions] and
     [n_way_meaning] of the Model file).
   - [add_equation_carried], [add_env_extension_call_carried],
     [add_is_int_relation_carried], [add_get_tag_relation_carried] and
     [meet_carried]: under the premise, each call has
     [passed_carried].
   - [join_point_passed_carried]: the join at a join point has
     [passed_carried] from the source to the answer, where every
     answer of the meet that it is given has it. It is
     [join_passed_carried] of PassedOverJoin.v with [passed_carried]
     in the place of [steady_passed].
   - [inner_join_passed_carried]: THE JOIN INSIDE THE MEET
     ([model_join_scoped_envs], FlambdaJoinMeet.v) has
     [passed_carried] from the typing environment of the environment
     given to that of the answer. Its premises: every answer of the
     meet that the join is given has [passed_carried]; the typing
     environment given has [typing_env_fits]; and each environment
     joined has [scoped_env_of] from it (FlambdaMeetSpec.v). The last
     two are premises of the model's contract of that join
     ([join_scoped_envs_keeps]). The proof takes the first phases from
     the model's [scoped_envs_first_phases].

   The premise is not proved here of the model's meet with its n-way
   join inside. *)

From Stdlib Require Import ZArith List Bool PeanoNat.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList OxCamlOption.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaContainerTypesSpec FlambdaSemanticsSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaBindingTime FlambdaEnvAliases FlambdaEnvAliasesSpec
  FlambdaTypingEnv FlambdaTypingEnvSpec FlambdaTypingEnvInvariantSpec
  FlambdaTypingEnvInvariantProofs FlambdaJoinEnv FlambdaJoinSpec
  FlambdaJoinEnvSpec FlambdaJoinStateSpec FlambdaJoinDefineSpec
  FlambdaJoinDefineProofs FlambdaJoinAddsSpec FlambdaJoinAddsProofs
  FlambdaMeetGrammar FlambdaExpandHead FlambdaMeetEnv FlambdaMeet
  FlambdaMeetSpec FlambdaJoinMeet FlambdaJoinMeetSpec FlambdaJoinMeetProofs
  MeetSteadyInterface1 MeetEnvSteady HoldsAliased HoldsAliasedMeet
  PassedOver MeetStepOnce PassedOverMeet PassedOverJoin
  TypesContractDraft32Spec TypesContractDraft32Model.
Import ListNotations.

(* ======================================================================== *)
(* The steps of a typing environment                                        *)
(* ======================================================================== *)

Lemma passed_carried_replace_equation (tenv : Typing_env.t) (n : name)
    (ty : flambda_type) :
  passed_carried tenv (Typing_env.replace_equation tenv n ty).
Proof.
  exact (steady_passed_carried _ _
           (steady_passed_replace_equation tenv n ty)).
Qed.

Lemma passed_carried_make_bottom (tenv : Typing_env.t) :
  passed_carried tenv (Typing_env.make_bottom tenv).
Proof.
  exact (steady_passed_carried _ _ (steady_passed_make_bottom tenv)).
Qed.

Lemma passed_carried_add_alias (tenv : Typing_env.t) (c1 c2 : simple)
    (result : Typing_env.add_alias_result) :
  Typing_env.add_alias tenv c1 c2 = Some (Ok result) ->
  may_be_aliased tenv c1 ->
  may_be_aliased tenv c2 ->
  passed_carried tenv (Typing_env.add_alias_result_t result).
Proof.
  intros Hadd Hc1 Hc2.
  exact (steady_passed_carried _ _
           (steady_passed_add_alias tenv c1 c2 result Hadd Hc1 Hc2)).
Qed.

(* A premise of a lemma of the walk of MeetEnvSteady.v, at
   [passed_carried] and [may_be_aliased]. *)
Ltac at_passed_carried Hin :=
  first
    [ exact Hin
    | exact passed_carried_refl
    | exact passed_carried_trans
    | exact passed_carried_replace_equation
    | exact passed_carried_make_bottom
    | exact passed_carried_add_alias
    | exact canonical_may_be_aliased
    | exact const_may_be_aliased
    | exact is_canonical_may_be_aliased
    | exact in_types_may_be_aliased ].

(* ======================================================================== *)
(* The two joins                                                            *)
(* ======================================================================== *)

Section Joins.

(* The meet of expanded types that the last phase of a join is given. *)
Variable mh : meet_expanded_head.

Hypothesis mh_in : meet_in passed_carried mh.

Lemma add_env_extension_carried (menv menv' : Meet_env.t)
    (extension : env_extension) :
  Meet_env.add_env_extension menv extension mh = Some menv' ->
  passed_carried (Meet_env.typing_env menv) (Meet_env.typing_env menv').
Proof.
  intros H.
  apply (add_env_extension_in passed_carried may_be_aliased) with (mh := mh)
    in H;
    [ exact H | at_passed_carried mh_in .. ].
Qed.

(* THE JOIN INSIDE THE MEET. *)
Theorem inner_join_passed_carried (join_choices : Join_env.choices)
    (join_depth : nat) (fuel : fuels) (initial_env result : Meet_env.t)
    (scoped_envs : list Typing_env.t) :
  let initial_tenv := Meet_env.typing_env initial_env in
  typing_env_fits initial_tenv ->
  (forall scoped_env : Typing_env.t,
     In scoped_env scoped_envs -> scoped_env_of initial_tenv scoped_env) ->
  model_join_scoped_envs join_choices join_depth fuel mh
    (Typing_env.current_scope initial_tenv) initial_env initial_tenv
    scoped_envs
  = Some result ->
  passed_carried initial_tenv (Meet_env.typing_env result).
Proof.
  intros initial_tenv Hfits Hscoped Hjoin.
  unfold model_join_scoped_envs, Join_env.cut_and_n_way_join in Hjoin.
  cbv zeta in Hjoin.
  destruct (Join_env.cut_for_joins _ _) as [envs | ] eqn:Hcut;
    [ | discriminate ].
  cbn [Join_env.names_to_avoid meet_env_functions] in Hjoin.
  fold initial_tenv in Hjoin, Hcut.
  set (avoid :=
         Meet_env.names_to_avoid initial_env
         ++ Join_env.variables_of_env initial_tenv
         ++ flat_map Join_env.variables_of_env scoped_envs) in *.
  destruct (Join_env.cut_and_n_way_join0 _ _ _ _ _ _ _ _ _ _)
    as [[[target definitions] names] | ] eqn:Hjoin0; [ | discriminate ].
  injection Hjoin as <-.
  destruct (Keyed.is_empty envs) eqn:Hempty.
  { unfold Join_env.cut_and_n_way_join0 in Hjoin0. rewrite Hempty in Hjoin0.
    injection Hjoin0 as <- _ _.
    exact (passed_carried_make_bottom initial_tenv). }
  destruct (cut_and_n_way_join0_replayed Meet_env.t meet_expanded_head
              meet_env_functions (join_parameters join_depth)
              (fuel_of_env fuel) join_choices
              (model_join_of_types join_depth fuel) mh avoid initial_env
              target initial_tenv envs definitions names Hempty Hjoin0)
    as (s1 & s2 & s3 & relations2 & relations3 & kept & equations
        & relation_equations & menv1 & Haliases & Hdelayed & Hloop & Hnames
        & Hadds & Hadd1 & Hadd2).
  destruct (scoped_envs_first_phases join_choices join_depth fuel initial_env
              scoped_envs envs s1 s2 s3 relations2 relations3 Hfits Hscoped
              Hcut Haliases Hdelayed Hloop) as (Htrue3 & _).
  destruct (last_phase_adds_kept _ _ _ _ _ _ _ _ Hadds)
    as [Hdistinct Hkept].
  subst names.
  cbn [Join_env.with_names_to_avoid Join_env.add_env_extension
         meet_env_functions] in Hadd1, Hadd2.
  set (menv_a :=
         Meet_env.with_names_to_avoid initial_env
           (Bindings_in_target_env.names_to_avoid (Join_env.bindings s3)))
    in *.
  assert (Hsource3 : Meet_env.typing_env menv_a = Join_env.source_env s3).
  { rewrite (proj2 (proj2 Htrue3)). reflexivity. }
  destruct (target_variables_fresh s3 menv_a kept (proj1 Htrue3) Hsource3
              Hkept Hdistinct) as [Hnodup Hfresh].
  pose proof (variables_defined_passed_carried _ menv_a Hnodup Hfresh)
    as Hdefined.
  exact (passed_carried_trans _ _ _ Hdefined
           (passed_carried_trans _ _ _
              (add_env_extension_carried _ _ _ Hadd1)
              (add_env_extension_carried _ _ _ Hadd2))).
Qed.

(* THE JOIN AT A JOIN POINT: [join_passed_carried] of PassedOverJoin.v,
   from [passed_carried] of the meet given in the place of
   [steady_passed]. *)
Theorem join_point_passed_carried (A : Type)
    (join_choices : Join_env.choices) (join_depth : nat) (fuel : fuels)
    (avoid : list variable) (inputs : join_inputs A) (target : Typing_env.t)
    (analysis : Analysis.t A) :
  join_inputs_well_formed typing_env_invariant avoid inputs ->
  uses_kinded inputs ->
  uses_agree_with_source_on_kinds inputs ->
  model_join_with join_choices join_depth fuel mh avoid inputs
  = Some (target, analysis) ->
  passed_carried (source inputs) target.
Proof.
  intros Hinputs Hkinded Hagree Hjoin.
  assert (Hcut :
    exists envs : Joined_envs.t,
      Join_env.cut_for_joins (cut_after inputs) (numbered_uses inputs)
      = Some envs).
  { unfold model_join_with, join_with, cut_and_n_way_join_with_analysis
      in Hjoin.
    cbv zeta in Hjoin. unfold numbered_uses.
    destruct (Join_env.cut_for_joins _ _) as [envs | ];
      [ exists envs; reflexivity | discriminate Hjoin ]. }
  destruct Hcut as [envs Hcut].
  destruct (join_with_unfold join_choices join_depth fuel mh avoid inputs
              target analysis envs Hjoin Hcut)
    as (target_env & definitions & names & Hjoin0 & ->).
  destruct (Keyed.is_empty envs) eqn:Hempty.
  { unfold Join_env.cut_and_n_way_join0 in Hjoin0. rewrite Hempty in Hjoin0.
    injection Hjoin0 as <- _ _.
    exact (passed_carried_make_bottom (source inputs)). }
  destruct (cut_and_n_way_join0_replayed Meet_env.t meet_expanded_head
              meet_env_functions (join_parameters join_depth)
              (fuel_of_env fuel) join_choices
              (model_join_of_types join_depth fuel) mh avoid
              (Meet_env.create (source inputs)) target_env (source inputs)
              envs definitions names Hempty Hjoin0)
    as (s1 & s2 & s3 & relations2 & relations3 & kept & equations
        & relation_equations & menv1 & Haliases & Hdelayed & Hloop & Hnames
        & Hadds & Hadd1 & Hadd2).
  change (Join_env.join_depth (join_parameters join_depth)) with join_depth
    in Hloop.
  destruct (inputs_first_phases join_choices join_depth fuel avoid inputs
              envs s1 s2 s3 relations2 relations3 Hinputs Hkinded Hagree Hcut
              Haliases Hdelayed Hloop) as (Htrue3 & _).
  destruct (last_phase_adds_kept _ _ _ _ _ _ _ _ Hadds)
    as [Hdistinct Hkept].
  subst names.
  cbn [Join_env.with_names_to_avoid Join_env.add_env_extension
         meet_env_functions] in Hadd1, Hadd2.
  set (menv_a :=
         Meet_env.with_names_to_avoid (Meet_env.create (source inputs))
           (Bindings_in_target_env.names_to_avoid (Join_env.bindings s3)))
    in *.
  assert (Hsource3 : Meet_env.typing_env menv_a = Join_env.source_env s3).
  { rewrite (proj2 (proj2 Htrue3)). reflexivity. }
  destruct (target_variables_fresh s3 menv_a kept (proj1 Htrue3) Hsource3
              Hkept Hdistinct) as [Hnodup Hfresh].
  pose proof (variables_defined_passed_carried _ menv_a Hnodup Hfresh)
    as Hdefined.
  exact (passed_carried_trans _ _ _ Hdefined
           (passed_carried_trans _ _ _
              (add_env_extension_carried _ _ _ Hadd1)
              (add_env_extension_carried _ _ _ Hadd2))).
Qed.

End Joins.

(* ======================================================================== *)
(* The functions that Simplify calls                                        *)
(* ======================================================================== *)

(* From an environment that has the invariant, a call that has
   [passed_carried] has [passed_kept]. *)
Lemma passed_carried_kept (tenv tenv' : Typing_env.t) :
  typing_env_invariant tenv ->
  passed_carried tenv tenv' ->
  passed_kept tenv tenv'.
Proof.
  intros Hinvariant H.
  destruct (H (invariant_defined_known tenv Hinvariant)) as [_ Hkept].
  exact (proj2 (Hkept (proj1 (proj2 (proj2 (invariant_parts tenv
                                              Hinvariant)))))).
Qed.

Section Calls.

Variable join : join_scoped_envs.
Variable choices : meet_choices.
Variable fuel : nat.

Let mh : meet_expanded_head := Meet.meet_expanded_head join choices fuel.

(* THE PREMISE: every answer of the meet of expanded types, at this
   fuel, has [passed_carried] from the environment given. *)
Hypothesis mh_in : meet_in passed_carried mh.

Lemma use_meet_env_carried (tenv tenv' : Typing_env.t)
    (f : Meet_env.t -> option Meet_env.t) :
  (forall env env' : Meet_env.t,
     f env = Some env' ->
     passed_carried (Meet_env.typing_env env) (Meet_env.typing_env env')) ->
  Meet_env.use_meet_env tenv f = Some tenv' ->
  passed_carried tenv tenv'.
Proof.
  unfold Meet_env.use_meet_env. intros Hf H.
  destruct (f (Meet_env.create tenv)) as [env' | ] eqn:Hcall;
    [ | discriminate H ].
  injection H as <-. exact (Hf _ _ Hcall).
Qed.

Theorem add_equation_carried (tenv tenv' : Typing_env.t) (n : name)
    (ty : flambda_type) :
  Flambda2_types.add_equation join choices fuel tenv n ty = Some tenv' ->
  passed_carried tenv tenv'.
Proof.
  apply use_meet_env_carried. intros env env' H.
  apply (add_equation_in passed_carried may_be_aliased) with (mh := mh) in H;
    [ exact H | at_passed_carried mh_in .. ].
Qed.

Theorem add_env_extension_call_carried (tenv tenv' : Typing_env.t)
    (extension : env_extension) :
  Flambda2_types.add_env_extension join choices fuel tenv extension
  = Some tenv' ->
  passed_carried tenv tenv'.
Proof.
  apply use_meet_env_carried. intros env env' H.
  exact (add_env_extension_carried mh mh_in _ _ _ H).
Qed.

Lemma add_relation_carried (tenv tenv' : Typing_env.t) (n : name)
    (scrutinee : simple) (name_ty : flambda_type)
    (scrutinee_head : variable -> head_of_kind_value) :
  Flambda2_types.add_relation join choices fuel tenv n scrutinee name_ty
    scrutinee_head
  = Some tenv' ->
  passed_carried tenv tenv'.
Proof.
  apply use_meet_env_carried. intros env env' H. cbv beta in H.
  destruct (Meet_env.add_equation env n name_ty
              (Meet.meet_expanded_head join choices fuel))
    as [env1 | ] eqn:Hfirst; [ | discriminate H ].
  apply (add_equation_in passed_carried may_be_aliased) with (mh := mh)
    in Hfirst;
    [ | at_passed_carried mh_in .. ].
  destruct n as [var | sym].
  - apply (add_equation_on_simple_in passed_carried may_be_aliased)
      with (mh := mh) in H;
      [ | at_passed_carried mh_in .. ].
    exact (passed_carried_trans _ _ _ Hfirst H).
  - injection H as <-. exact Hfirst.
Qed.

Theorem add_is_int_relation_carried (tenv tenv' : Typing_env.t)
    (n : name) (scrutinee : simple) :
  Flambda2_types.add_is_int_relation join choices fuel tenv n scrutinee
  = Some tenv' ->
  passed_carried tenv tenv'.
Proof. apply add_relation_carried. Qed.

Theorem add_get_tag_relation_carried (tenv tenv' : Typing_env.t)
    (n : name) (scrutinee : simple) :
  Flambda2_types.add_get_tag_relation join choices fuel tenv n scrutinee
  = Some tenv' ->
  passed_carried tenv tenv'.
Proof. apply add_relation_carried. Qed.

Theorem meet_carried (tenv tenv' : Typing_env.t)
    (t1 t2 ty : flambda_type) :
  Meet.meet join choices fuel tenv t1 t2 = Some (Or_bottom.Ok (ty, tenv')) ->
  passed_carried tenv tenv'.
Proof.
  unfold Meet.meet. intros H.
  destruct (Typing_env.is_bottom tenv); [ discriminate H | ].
  destruct (Meet_env.meet_type (Meet_env.create tenv) t1 t2
              (Meet.meet_expanded_head join choices fuel))
    as [result | ] eqn:Hmeet; [ | discriminate H ].
  destruct result as [r | r env']; [ discriminate H | ].
  destruct (is_obviously_bottom (extract_value r t1 t2));
    [ discriminate H | ].
  cbn [Meet_env.final_typing_env_strict] in H. injection H as _ <-.
  apply (meet_type_in passed_carried may_be_aliased) with (mh := mh)
    in Hmeet;
    [ exact Hmeet | at_passed_carried mh_in .. ].
Qed.

(* THE LAW, under the premise: a call of [call_step], on an environment
   that has the invariant, keeps what the environment passes over. The
   model's library is with any join inside the meet and any choices. *)
Theorem call_keeps_passed_over_where_carried (A : Type)
    (join_choices : Join_env.choices) (join_depth : nat) (join_fuel : fuels)
    (target_width : Contract.width) :
  Contract.law_call_keeps_passed_over
    (model_functions join choices fuel A join_choices join_depth join_fuel
       target_width)
    (model_meaning join choices fuel A join_choices join_depth join_fuel
       target_width).
Proof.
  intros te0 te0' x0 Hfits Hstep.
  pose proof (proj1 Hfits) as Hinvariant.
  apply passed_kept_passed_over.
  destruct Hstep
    as [ te te' x k Hfresh Hadd
       | te te' sym Hadd
       | te te' n t Hadd
       | te te' n scrutinee Hadd
       | te te' n scrutinee Hadd
       | te te' t1 t2 t Hcall
       | te te' equations Hcall
       | te te' cut_after us a Hfit Hcall ].
  - cbn in Hadd. injection Hadd as <-.
    exact (PassedOver.add_variable_definition_passed_kept te x k
             Name_mode.normal
             (not_known join choices fuel A join_choices join_depth
                join_fuel target_width te x Hfresh)).
  - cbn in Hadd. injection Hadd as <-.
    exact (PassedOver.add_symbol_definition_passed_kept te sym).
  - exact (passed_carried_kept _ _ Hinvariant
             (add_equation_carried te te' n t Hadd)).
  - exact (passed_carried_kept _ _ Hinvariant
             (add_get_tag_relation_carried te te' n scrutinee Hadd)).
  - exact (passed_carried_kept _ _ Hinvariant
             (add_is_int_relation_carried te te' n scrutinee Hadd)).
  - destruct (meet_call join choices fuel A join_choices join_depth
                join_fuel target_width te t1 t2 _ Hcall)
      as (r & Hmeet & Hr).
    destruct r as [[t' te''] | ]; cbn in Hr; [ | discriminate Hr ].
    injection Hr as <- <-.
    exact (passed_carried_kept _ _ Hinvariant
             (meet_carried te te'' t1 t2 t' Hmeet)).
  - exact (passed_carried_kept _ _ Hinvariant
             (add_env_extension_call_carried te te'
                (Env_extension equations) Hcall)).
  - destruct (inputs_of_fit join choices fuel A join_choices join_depth
                join_fuel target_width te cut_after us Hfit)
      as (Hinputs & Hkinded & Hagree & _).
    exact (passed_carried_kept _ _ Hinvariant
             (join_point_passed_carried mh mh_in A join_choices join_depth
                join_fuel (model_avoid A te us)
                (model_join_inputs A te cut_after us) te' a Hinputs Hkinded
                Hagree
                (join_call join choices fuel A join_choices join_depth
                   join_fuel target_width te te' cut_after us a Hcall))).
Qed.

End Calls.

(* The case of the model's n-way join inside the meet. *)
Theorem n_way_call_keeps_passed_over_where_carried (A : Type)
    (join_choices : Join_env.choices) (choices : meet_choices)
    (join_depth : nat) (fuel : fuels) (target_width : Contract.width) :
  meet_in passed_carried
    (Meet.meet_expanded_head
       (model_join_scoped_envs join_choices join_depth fuel) choices
       (fuel_of_meet fuel)) ->
  Contract.law_call_keeps_passed_over
    (n_way_functions A join_choices choices join_depth fuel target_width)
    (n_way_meaning A join_choices choices join_depth fuel target_width).
Proof.
  intros Hmeet.
  exact (call_keeps_passed_over_where_carried
           (model_join_scoped_envs join_choices join_depth fuel) choices
           (fuel_of_meet fuel) Hmeet A join_choices join_depth fuel
           target_width).
Qed.
