(* K: the law of what is passed over, for the model whose meet has its
   n-way join inside, with choices that do not define a known variable
   again.

   [n_way_call_keeps_passed_over]: the model's library with the
   model's n-way join inside the meet ([n_way_functions] and
   [n_way_meaning] of the Model file of draft 32) has
   [law_call_keeps_passed_over], for every type of identifiers of
   uses, test for recovering relations, depth and fuel of the join,
   and width. ITS ONE PREMISE is [define_again choices = false].
   [n_way_call_keeps_passed_over_at_get_tag_of_blocks] is the case of
   the choices [only_get_tag_of_blocks]; it has no premise.

   The parts.
   - [n_way_meet_carried]: with that join inside, every answer of the
     meet of expanded types has [passed_carried] from the environment
     given, at every fuel. This is the premise of PassedCarried.v.
   - [carried_at_every_fuel]: the same for any join inside that has
     [join_carried], by induction on the fuel with the walk of
     MeetStepCarried.v.
   - [model_join_carried]: THE MODEL'S N-WAY JOIN HAS [join_carried].
     Nothing is asked of the environments joined but that each has
     [passed_carried] from the first. The variables that the join
     defines in its answer are those that it has brought in and some
     of those that it has made. The first environment knows none of
     them: [first_phases_imports] (JoinImportsKept.v) for those
     brought in, and the model's [first_phases_names] for those made.
     No variable is in both: one brought in is known to an
     environment joined, so it is a name to avoid, and one made is
     not.

   [join_carried join]: at every meet of expanded types of which every
   answer has [passed_carried], the join has [join_carries
   passed_carried] (MeetStepCarried.v). *)

From Stdlib Require Import ZArith List Bool PeanoNat.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList OxCamlOption.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaContainerTypesSpec FlambdaContainerTypesProofs FlambdaSemanticsSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeEqualSpec FlambdaBindingTime FlambdaEnvAliases
  FlambdaEnvAliasesSpec FlambdaTypingEnv FlambdaTypingEnvSpec
  FlambdaTypingEnvInvariantSpec FlambdaTypingEnvInvariantProofs FlambdaJoinEnv
  FlambdaJoinSpec FlambdaJoinEnvSpec FlambdaJoinEnvProofs
  FlambdaJoinStateSpec FlambdaJoinStateProofs FlambdaJoinDefineSpec
  FlambdaJoinDefineProofs FlambdaJoinAddsSpec FlambdaJoinAddsProofs
  FlambdaJoinNamesSpec FlambdaJoinNamesProofs FlambdaJoinTypes
  FlambdaMeetGrammar FlambdaExpandHead FlambdaMeetEnv FlambdaMeet
  FlambdaMeetSpec FlambdaMeetChoicesSpec FlambdaJoinMeet FlambdaJoinMeetSpec
  FlambdaJoinMeetProofs
  MeetSteadyInterface1 MeetEnvSteady HoldsAliased HoldsAliasedMeet
  PassedOver MeetStepOnce PassedOverMeet PassedOverJoin
  TypesContractDraft32Spec TypesContractDraft32Model PassedCarried
  JoinImportsKept MeetStepCarried.
Import ListNotations.

(* ======================================================================== *)
(* What the walk asks of the relation                                       *)
(* ======================================================================== *)

Lemma passed_carried_assume (tenv tenv' : Typing_env.t) :
  (defined_known tenv -> passed_carried tenv tenv') ->
  passed_carried tenv tenv'.
Proof. intros H Hknown. exact (H Hknown Hknown). Qed.

Lemma passed_carried_increment_scope (tenv : Typing_env.t) :
  passed_carried tenv (Typing_env.increment_scope tenv).
Proof.
  exact (steady_passed_carried _ _ (steady_passed_increment_scope tenv)).
Qed.

(* The definition in types of a variable that the environment does not
   know. *)
Lemma definition_in_types_carried (env env' : Meet_env.t) (x : variable)
    (kind : flambda_kind) :
  Meet_env.add_definition env (Name_var x) Name_mode.in_types kind
  = Some env' ->
  Typing_env.mem None (Meet_env.typing_env env) (Name_var x) = false ->
  passed_carried (Meet_env.typing_env env) (Meet_env.typing_env env').
Proof.
  unfold Meet_env.add_definition, Typing_env.add_definition.
  intros Hadd Hunknown. injection Hadd as <-.
  cbn [Meet_env.typing_env Meet_env.with_typing_env].
  exact (add_variable_definition_passed_carried _ x kind Name_mode.in_types
           Hunknown).
Qed.

(* The four functions of [Meet_env] that a step of the meet calls. *)
Lemma meet_env_functions_carried :
  MeetStepCarried.meet_env_functions_R passed_carried.
Proof.
  intros mh Hmh.
  assert (Hin : meet_in passed_carried mh) by exact Hmh.
  refine (conj _ (conj _ (conj _ _))).
  - intros env env' n ty H.
    apply (add_equation_strict_in passed_carried may_be_aliased)
      with (mh := mh) in H;
      [ exact H | at_passed_carried Hin .. ].
  - intros env env' extension H.
    apply (add_env_extension_strict_in passed_carried may_be_aliased)
      with (mh := mh) in H;
      [ exact H | at_passed_carried Hin .. ].
  - intros env env' s1 s2 H.
    apply (add_alias_in passed_carried may_be_aliased) with (mh := mh) in H;
      [ exact H | at_passed_carried Hin .. ].
  - intros env env' t1 t2 r H.
    apply (meet_type_in passed_carried may_be_aliased) with (mh := mh) in H;
      [ exact H | at_passed_carried Hin .. ].
Qed.

(* ======================================================================== *)
(* The meet of expanded types, for a join that carries                      *)
(* ======================================================================== *)

(* One step of the meet of expanded types. *)
Theorem meet_expanded_head_step_carried (join : join_scoped_envs)
    (choices : meet_choices) (mh_rec : meet_expanded_head) :
  define_again choices = false ->
  MeetStepCarried.join_carries passed_carried join mh_rec ->
  meet_in passed_carried mh_rec ->
  meet_in passed_carried (meet_expanded_head_step join choices mh_rec).
Proof.
  exact (MeetStepCarried.meet_expanded_head_step_keeps_carried_once
           passed_carried passed_carried_refl passed_carried_trans
           passed_carried_assume passed_carried_increment_scope
           definition_in_types_carried meet_env_functions_carried join
           choices mh_rec).
Qed.

(* What is asked of the join inside the meet. *)
Definition join_carried (join : join_scoped_envs) : Prop :=
  forall mh : meet_expanded_head,
    meet_in passed_carried mh ->
    MeetStepCarried.join_carries passed_carried join mh.

(* With such a join inside the meet, every answer of the meet of
   expanded types has [passed_carried], at every fuel. *)
Theorem carried_at_every_fuel (join : join_scoped_envs)
    (choices : meet_choices) :
  define_again choices = false ->
  join_carried join ->
  forall fuel : nat,
    meet_in passed_carried (Meet.meet_expanded_head join choices fuel).
Proof.
  intros Honce Hjoin fuel. induction fuel as [ | fuel IH].
  - intros menv menv' e1 e2 r H. discriminate H.
  - exact (meet_expanded_head_step_carried join choices _ Honce
             (Hjoin _ IH) IH).
Qed.

(* ======================================================================== *)
(* The model's n-way join                                                   *)
(* ======================================================================== *)

Theorem model_join_carried (join_choices : Join_env.choices)
    (join_depth : nat) (fuel : fuels) :
  join_carried (model_join_scoped_envs join_choices join_depth fuel).
Proof.
  intros mh Hmh cut_after initial_env result scoped_envs Hknown Hscoped Hjoin.
  set (initial_tenv := Meet_env.typing_env initial_env) in *.
  unfold model_join_scoped_envs, Join_env.cut_and_n_way_join in Hjoin.
  cbv zeta in Hjoin.
  destruct (Join_env.cut_for_joins _ _) as [envs | ] eqn:Hcut;
    [ | discriminate ].
  cbn [Join_env.names_to_avoid meet_env_functions] in Hjoin.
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
  (* The names: no variable made is a name to avoid. *)
  destruct (join_parameters_sound join_depth) as [Hfresh _].
  destruct (first_phases_names (model_join_of_types join_depth fuel)
              join_choices (join_parameters join_depth) (fuel_of_env fuel)
              avoid initial_tenv envs s1 s2 s3 relations2 relations3
              (n_way_join_keeps_names (join_parameters join_depth)
                 (fuel_of_env fuel) (fuel_of_types fuel) expand_head_for_join
                 reduce_head_of_kind_naked_immediate type_eqb block_shape_eqb
                 Hfresh)
              Hfresh Haliases Hdelayed Hloop) as [_ Hmade].
  (* The variables brought in. *)
  destruct (first_phases_imports (model_join_of_types join_depth fuel)
              join_choices (join_parameters join_depth) (fuel_of_env fuel)
              avoid initial_tenv envs s1 s2 s3 relations2 relations3
              (n_way_join_keeps_imports (join_parameters join_depth)
                 (fuel_of_env fuel) (fuel_of_types fuel) expand_head_for_join
                 reduce_head_of_kind_naked_immediate type_eqb block_shape_eqb)
              Haliases Hdelayed Hloop) as (Henvs3 & Hsource3 & Himports).
  destruct (last_phase_adds_kept _ _ _ _ _ _ _ _ Hadds)
    as [Hdistinct Hkept].
  subst names.
  cbn [Join_env.with_names_to_avoid Join_env.add_env_extension
         meet_env_functions] in Hadd1, Hadd2.
  set (menv_a :=
         Meet_env.with_names_to_avoid initial_env
           (Bindings_in_target_env.names_to_avoid (Join_env.bindings s3)))
    in *.
  (* An environment joined is one of those given. *)
  assert (Hfound :
    forall (index : Index.t) (use : Typing_env.t),
      Joined_envs.get_nth_joined_env envs index = Some use ->
      In use scoped_envs).
  { intros index use Huse. apply get_nth_lookup in Huse.
    destruct Huse as [equations0 Hlookup].
    destruct (cut_for_joins_found _ _ _ Hcut _ _ _ Hlookup) as [Hin _].
    apply number_in in Hin. exact (nth_error_In _ _ Hin). }
  (* A variable brought in is a name to avoid, and the first
     environment does not know it. *)
  assert (Himported :
    forall x : variable,
      is_imported s3 x ->
      In x avoid /\ Typing_env.mem None initial_tenv (Name_var x) = false).
  { intros x Hx. destruct (Himports x Hx) as [Hsource [kind Hkind]].
    split; [ | exact Hsource ].
    rewrite <- Henvs3 in Hkind.
    destruct (kind_of_imported_var_known s3 x kind Hkind)
      as [index [use [Huse Hknows]]].
    unfold Join_env.joined_env in Huse. rewrite Henvs3 in Huse.
    apply in_or_app. right. apply in_or_app. right. apply in_flat_map.
    exists use.
    split; [ exact (Hfound index use Huse) | ].
    apply variables_of_env_knows. exact Hknows. }
  (* The first environment does not know a variable made. *)
  assert (Hmade_new :
    forall x : variable,
      is_existential s3 x ->
      Typing_env.mem None initial_tenv (Name_var x) = false).
  { intros x Hx.
    destruct (Typing_env.mem None initial_tenv (Name_var x)) eqn:Hmem;
      [ exfalso | reflexivity ].
    apply (Hmade x Hx). apply in_or_app. right. apply in_or_app. left.
    apply variables_of_env_knows. exact Hmem. }
  set (imported :=
         Bindings_in_target_env.imported_variables_in_order
           (Join_env.bindings s3)) in *.
  assert (Himported_keys :
    forall x : variable, In x (map fst imported) <-> is_imported s3 x).
  { intros x. exact (in_order_keys _ x). }
  assert (Hkept_existential :
    forall x : variable, In x (map fst kept) -> is_existential s3 x).
  { intros x Hx. apply in_map_iff in Hx. destruct Hx as [[y k] [Heq Hin]].
    cbn in Heq. subst y. apply is_bound_lookup. exists k.
    exact (in_order_lookup _ _ _ (Hkept _ Hin)). }
  assert (Hnodup : NoDup (map fst (imported ++ kept))).
  { rewrite map_app. apply NoDup_app.
    - apply in_order_distinct.
    - exact Hdistinct.
    - intros x Hi Hk.
      exact (Hmade x (Hkept_existential x Hk)
               (proj1 (Himported x (proj1 (Himported_keys x) Hi)))). }
  assert (Hnew :
    forall x : variable,
      In x (map fst (imported ++ kept)) ->
      Typing_env.mem None (Meet_env.typing_env menv_a) (Name_var x) = false).
  { intros x Hx. rewrite map_app in Hx. apply in_app_or in Hx.
    change (Meet_env.typing_env menv_a) with initial_tenv.
    destruct Hx as [Hx | Hx].
    - exact (proj2 (Himported x (proj1 (Himported_keys x) Hx))).
    - exact (Hmade_new x (Hkept_existential x Hx)). }
  pose proof (variables_defined_passed_carried _ menv_a Hnodup Hnew)
    as Hdefined.
  exact (passed_carried_trans _ _ _ Hdefined
           (passed_carried_trans _ _ _
              (add_env_extension_carried mh Hmh _ _ _ Hadd1)
              (add_env_extension_carried mh Hmh _ _ _ Hadd2))).
Qed.

(* ======================================================================== *)
(* K                                                                        *)
(* ======================================================================== *)

(* The premise of PassedCarried.v, of the model's meet with its n-way
   join inside. *)
Theorem n_way_meet_carried (join_choices : Join_env.choices)
    (choices : meet_choices) (join_depth : nat) (fuel : fuels) :
  define_again choices = false ->
  forall meet_fuel : nat,
    meet_in passed_carried
      (Meet.meet_expanded_head
         (model_join_scoped_envs join_choices join_depth fuel) choices
         meet_fuel).
Proof.
  intros Honce.
  exact (carried_at_every_fuel _ choices Honce
           (model_join_carried join_choices join_depth fuel)).
Qed.

(* K. *)
Theorem n_way_call_keeps_passed_over (A : Type)
    (join_choices : Join_env.choices) (choices : meet_choices)
    (join_depth : nat) (fuel : fuels) (target_width : Contract.width) :
  define_again choices = false ->
  Contract.law_call_keeps_passed_over
    (n_way_functions A join_choices choices join_depth fuel target_width)
    (n_way_meaning A join_choices choices join_depth fuel target_width).
Proof.
  intros Honce.
  exact (n_way_call_keeps_passed_over_where_carried A join_choices choices
           join_depth fuel target_width
           (n_way_meet_carried join_choices choices join_depth fuel Honce
              (fuel_of_meet fuel))).
Qed.

(* K at the choices of the witness. *)
Theorem n_way_call_keeps_passed_over_at_get_tag_of_blocks (A : Type)
    (join_choices : Join_env.choices) (join_depth : nat) (fuel : fuels)
    (target_width : Contract.width) :
  Contract.law_call_keeps_passed_over
    (n_way_functions A join_choices only_get_tag_of_blocks join_depth fuel
       target_width)
    (n_way_meaning A join_choices only_get_tag_of_blocks join_depth fuel
       target_width).
Proof.
  exact (n_way_call_keeps_passed_over A join_choices only_get_tag_of_blocks
           join_depth fuel target_width eq_refl).
Qed.
