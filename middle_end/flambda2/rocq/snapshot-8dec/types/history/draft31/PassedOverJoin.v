(* The model's join of environments keeps what the fork passes over.

   The join is [model_join_with] (FlambdaJoinMeetSpec.v), for any
   choices, depth, fuel and names to avoid, with any number of uses.
   The inputs are those of the contract of the join:
   [join_inputs_well_formed typing_env_invariant], [uses_kinded] and
   [uses_agree_with_source_on_kinds] (FlambdaJoinSpec.v). The answer is
   made from the source (the fork): the join defines variables in it,
   and its last phase adds equations to it by two calls of
   [Meet_env.add_env_extension], which is given a meet of expanded
   types. Where no use is joined the answer is the source made bottom.

   The variables that the join defines are the variables brought in
   and variables that the join has made. On such inputs no one of them
   is defined twice and the source knows none
   ([target_variables_fresh], FlambdaJoinMeetProofs.v). So no variable
   that the source knows gets a new binding time or name mode.

   - [variables_defined_passed_carried]: defining variables that an
     environment does not know, each once, has [passed_carried]
     (PassedOverMeet.v).
   - [join_passed_carried]: every answer of the meet given is in
     [steady_passed] (PassedOverMeet.v). Then the join has
     [passed_carried] from the source to the answer.
   - [join_keeps_passed_over_with]: so the answer passes over what the
     source passes over.
   - [join_keeps_passed_over]: the same where the meet given is the
     model's, with choices that do not define a known variable again
     and a join inside it that answers the typing environment that it
     is given.
   - [let_variable_through_join]: the Let of a simple, calls up to the
     fork, the join, and calls after it; in the last environment
     neither query answers the variable of the Let. *)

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
  PassedOver MeetStepOnce PassedOverMeet.
Import ListNotations.

(* ======================================================================== *)
(* The variables that the join defines                                      *)
(* ======================================================================== *)

(* Variables that the environment does not know are defined, each
   once. *)
Lemma variables_defined_passed_carried (vars : list (variable * flambda_kind)) :
  forall menv : Meet_env.t,
    NoDup (map fst vars) ->
    (forall x : variable,
       In x (map fst vars) ->
       Typing_env.mem None (Meet_env.typing_env menv) (Name_var x) = false) ->
    passed_carried (Meet_env.typing_env menv)
      (Meet_env.typing_env (variables_defined meet_env_functions menv vars)).
Proof.
  unfold variables_defined.
  induction vars as [ | [x k] vars IH]; intros menv Hdistinct Hnew.
  - apply passed_carried_refl.
  - cbn [List.fold_left fst snd map] in Hdistinct, Hnew |- *.
    cbn [Join_env.add_variable_definition meet_env_functions].
    inversion Hdistinct as [ | x0 l Hnot_in Hdistinct' ]. subst x0 l.
    apply (passed_carried_trans _
             (Meet_env.typing_env
                (Meet_env.add_variable_definition menv x k
                   Name_mode.in_types))).
    + exact (add_variable_definition_passed_carried
               (Meet_env.typing_env menv) x k Name_mode.in_types
               (Hnew x (or_introl eq_refl))).
    + apply IH; [ exact Hdistinct' | ].
      intros y Hy.
      change (Meet_env.typing_env
                (Meet_env.add_variable_definition menv x k
                   Name_mode.in_types))
        with (Typing_env.add_variable_definition (Meet_env.typing_env menv)
                x k Name_mode.in_types).
      rewrite mem_add_variable_definition;
        [ exact (Hnew y (or_intror Hy)) | ].
      intros ->. exact (Hnot_in Hy).
Qed.

(* ======================================================================== *)
(* What the fork passes over                                                *)
(* ======================================================================== *)

Section Join_passed.

(* The meet of expanded types that the last phase of the join is
   given. *)
Variable mh : meet_expanded_head.

Hypothesis mh_in : meet_in steady_passed mh.

Lemma add_env_extension_passed_carried (menv menv' : Meet_env.t)
    (extension : env_extension) :
  Meet_env.add_env_extension menv extension mh = Some menv' ->
  passed_carried (Meet_env.typing_env menv) (Meet_env.typing_env menv').
Proof.
  intros H. apply steady_passed_carried.
  apply (add_env_extension_in steady_passed may_be_aliased) with (mh := mh)
    in H;
    [ exact H | at_steady_passed mh_in .. ].
Qed.

(* The join keeps the invariant [defined_known], the classes and what
   is passed over, from the source to the answer. *)
Theorem join_passed_carried (A : Type) (join_choices : Join_env.choices)
    (join_depth : nat) (fuel : fuels) (avoid : list variable)
    (inputs : join_inputs A) (target : Typing_env.t)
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
  { (* No environment to join: the answer is the source made bottom. *)
    unfold Join_env.cut_and_n_way_join0 in Hjoin0. rewrite Hempty in Hjoin0.
    injection Hjoin0 as <- _ _.
    exact (steady_passed_carried _ _
             (steady_passed_make_bottom (source inputs))). }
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
              (add_env_extension_passed_carried _ _ _ Hadd1)
              (add_env_extension_passed_carried _ _ _ Hadd2))).
Qed.

(* KEPT by the join: what the source passes over, the answer passes
   over, for any number of uses. *)
Theorem join_keeps_passed_over_with (A : Type)
    (join_choices : Join_env.choices) (join_depth : nat) (fuel : fuels)
    (avoid : list variable) (inputs : join_inputs A) (target : Typing_env.t)
    (analysis : Analysis.t A) (x : variable) :
  join_inputs_well_formed typing_env_invariant avoid inputs ->
  uses_kinded inputs ->
  uses_agree_with_source_on_kinds inputs ->
  model_join_with join_choices join_depth fuel mh avoid inputs
  = Some (target, analysis) ->
  passed_over (source inputs) x ->
  passed_over target x.
Proof.
  intros Hinputs Hkinded Hagree Hjoin. apply passed_kept_passed_over.
  pose proof (proj1 (proj1 Hinputs)) as Hinvariant.
  destruct (join_passed_carried A join_choices join_depth fuel avoid inputs
              target analysis Hinputs Hkinded Hagree Hjoin
              (invariant_defined_known _ Hinvariant)) as [_ Hkept].
  exact (proj2 (Hkept (proj1 (proj2 (proj2 (invariant_parts _
                                              Hinvariant)))))).
Qed.

End Join_passed.

Section Join_and_calls.

Variable join : join_scoped_envs.
Variable choices : meet_choices.
Variable fuel : nat.

Hypothesis defines_once : define_again choices = false.
Hypothesis join_answers : join_answers_its_env join.

(* The same, where the meet is the model's, with choices that do not
   define a known variable again and a join inside it that answers the
   environment that it is given. *)
Theorem join_keeps_passed_over (A : Type) (join_choices : Join_env.choices)
    (join_depth : nat) (join_fuel : fuels) (avoid : list variable)
    (inputs : join_inputs A) (target : Typing_env.t)
    (analysis : Analysis.t A) (x : variable) :
  join_inputs_well_formed typing_env_invariant avoid inputs ->
  uses_kinded inputs ->
  uses_agree_with_source_on_kinds inputs ->
  model_join_with join_choices join_depth join_fuel
    (Meet.meet_expanded_head join choices fuel) avoid inputs
  = Some (target, analysis) ->
  passed_over (source inputs) x ->
  passed_over target x.
Proof.
  exact (join_keeps_passed_over_with
           (Meet.meet_expanded_head join choices fuel)
           (meet_expanded_head_steady_passed join choices fuel defines_once
              join_answers)
           A join_choices join_depth join_fuel avoid inputs target analysis
           x).
Qed.

(* A path with a join. The environment has the invariant, is not
   bottom, has no bottom type and does not know the variable. The
   first query answers a type for a simple; the variable is defined at
   the kind of that type and given the type; calls lead to the fork;
   the join answers; other calls follow, to an environment that has
   the invariant. There neither query answers the variable, whatever
   simple is asked about. *)
Theorem let_variable_through_join (A : Type)
    (tenv tenv1 tenv3 : Typing_env.t) (x : variable)
    (name_mode : Name_mode.t) (s c : simple) (ty : flambda_type)
    (join_choices : Join_env.choices) (join_depth : nat) (join_fuel : fuels)
    (avoid : list variable) (inputs : join_inputs A) (target : Typing_env.t)
    (analysis : Analysis.t A) :
  typing_env_invariant tenv ->
  no_bottom_types tenv ->
  Typing_env.is_bottom tenv = false ->
  Typing_env.mem None tenv (Name_var x) = false ->
  Typing_env.type_simple_in_term_exn tenv (Some Name_mode.normal) s
  = Some (Some (ty, c)) ->
  Flambda2_types.add_equation join choices fuel
    (Typing_env.add_variable_definition tenv x (kind ty) name_mode)
    (Name_var x) ty
  = Some tenv1 ->
  calls join choices fuel tenv1 (source inputs) ->
  join_inputs_well_formed typing_env_invariant avoid inputs ->
  uses_kinded inputs ->
  uses_agree_with_source_on_kinds inputs ->
  model_join_with join_choices join_depth join_fuel
    (Meet.meet_expanded_head join choices fuel) avoid inputs
  = Some (target, analysis) ->
  calls join choices fuel target tenv3 ->
  typing_env_invariant tenv3 ->
  (forall (s' c' : simple) (ty' : flambda_type),
     Typing_env.type_simple_in_term_exn tenv3 (Some Name_mode.normal) s'
     = Some (Some (ty', c')) ->
     c' <> Var x)
  /\ forall s' c' : simple,
       Typing_env.get_canonical_simple_exn tenv3 (Some Name_mode.normal) None
         s'
       = Some (Some c') ->
       c' <> Var x.
Proof.
  intros Hinvariant Hno_bottom Hnot_bottom Hunknown Hquery Hadd Hto_fork
    Hinputs Hkinded Hagree Hjoin Hafter Hinvariant3.
  pose proof (let_of_simple_invariant join choices fuel tenv tenv1 x
                name_mode s c ty Hinvariant Hunknown Hquery Hadd)
    as Hinvariant1.
  pose proof (let_of_simple_made join choices fuel tenv tenv1 x name_mode s c
                ty Hinvariant Hno_bottom Hnot_bottom Hunknown Hquery Hadd)
    as Hmade.
  pose proof (meet_expanded_head_steady_passed join choices fuel defines_once
                join_answers) as Hmeet.
  pose proof
    (passed_carried_trans _ _ _
       (calls_passed_carried join choices fuel defines_once join_answers _ _
          Hto_fork)
       (passed_carried_trans _ _ _
          (join_passed_carried _ Hmeet A join_choices join_depth join_fuel
             avoid inputs target analysis Hinputs Hkinded Hagree Hjoin)
          (calls_passed_carried join choices fuel defines_once join_answers
             _ _ Hafter)))
    as Hcarried.
  destruct (Hcarried (invariant_defined_known tenv1 Hinvariant1))
    as [_ Hkept].
  pose proof
    (passed_kept_passed_over tenv1 tenv3 x
       (proj2 (Hkept (proj1 (proj2 (proj2 (invariant_parts tenv1
                                             Hinvariant1))))))
       Hmade) as Hpassed.
  split.
  - intros s' c' ty'.
    exact (passed_over_not_typed tenv3 x s' c' ty' Hinvariant3 Hpassed).
  - intros s' c'.
    exact (passed_over_not_canonical tenv3 x s' c' Hinvariant3 Hpassed).
Qed.

End Join_and_calls.
