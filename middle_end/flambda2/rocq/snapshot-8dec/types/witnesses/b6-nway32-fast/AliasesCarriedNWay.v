(* The two laws of the aliases, for the model whose meet has its n-way
   join inside: no premise, for any choices of the meet.

   - [n_way_meet_aliases_carried]: with the model's n-way join inside
     ([model_join_scoped_envs], FlambdaJoinMeet.v), every answer of the
     meet of expanded types has [aliases_carried] from the environment
     given, at every fuel and for ANY choices. This is the premise of
     AliasesCarried.v.
   - [n_way_alias_made] and [n_way_call_keeps_equal]: so the model's
     library with that join inside ([n_way_functions] and
     [n_way_meaning] of the Model file of draft 32) has
     [law_alias_made] and [law_call_keeps_equal], for every type of
     identifiers of uses, test for recovering relations, depth and
     fuel of the join, and width.
   - [nway_alias_made] and [nway_call_keeps_equal]: the same two laws
     of [nway_functions] with the meaning [nway_meaning]
     (NwayFirstClass.v), at the choices [only_get_tag_of_blocks].
   - [nway_model_has_the_second_class]: THE RECORD
     [second_class_slice] of TypesContractDraft32Spec.v, of
     [nway_functions] and [nway_meaning], WITH NO PREMISE. It is B6's
     [nway_model_has_the_second_class_under_two] (JoinOneUseProved.v)
     with its two premises paid.

   The parts.
   - [aliases_carried_at_every_fuel]: the premise holds at every fuel
     for any join inside that has [join_aliases_carried], by induction
     on the fuel with the walk of B6's MeetStepCarried.v
     ([meet_expanded_head_step_keeps_carried_where]).
   - [define_in_types_aliases_carried]: the one function by which a
     step of the meet defines a variable has the relation, for EVERY
     variable and every choice: the definition of a variable leaves
     the aliases and the flag of bottom as they are. So the premise
     [define_again choices = false] of B6's law of what is passed over
     is not needed here.
   - [model_join_aliases_carried]: THE MODEL'S N-WAY JOIN HAS
     [join_aliases_carried]. Nothing is asked of the environments
     joined. The answer is made from the environment given by
     definitions of variables and two calls of
     [Meet_env.add_env_extension] ([join0_related] of
     HoldsAliasedJoin.v, which is for any relation that those steps
     keep).

   [join_aliases_carried join]: at every meet of expanded types of
   which every answer has [aliases_carried], the join has
   [join_carries aliases_carried] (MeetStepCarried.v).

   This file follows no file of the compiler. Nothing here is in the
   tree. *)

From Stdlib Require Import ZArith List Bool PeanoNat.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList OxCamlOption.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaContainerTypesSpec FlambdaSemanticsSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaBindingTime FlambdaEnvAliases FlambdaEnvAliasesSpec
  FlambdaTypingEnv FlambdaTypingEnvSpec FlambdaTypingEnvInvariantSpec
  FlambdaTypingEnvInvariantProofs FlambdaJoinEnv FlambdaJoinSpec
  FlambdaJoinEnvSpec FlambdaMeetGrammar FlambdaExpandHead FlambdaMeetEnv
  FlambdaMeet FlambdaMeetSpec FlambdaMeetChoicesSpec FlambdaJoinMeet
  FlambdaJoinMeetSpec MeetSteadyInterface1 MeetEnvSteady HoldsAliased
  HoldsAliasedMeet HoldsAliasedJoin TypesContractDraft32Spec
  TypesContractDraft32Model MeetStepCarried AliasesCarried NwayFirstClass
  NwayFirstClassNoPremise JoinOneUseProved.
Import ListNotations.

(* ======================================================================== *)
(* What the walk asks of the relation                                       *)
(* ======================================================================== *)

(* The definition in types of a variable, known or not. *)
Lemma define_in_types_aliases_carried (choices : meet_choices)
    (env env' : Meet_env.t) (x : variable) (kind : flambda_kind) :
  define_in_types choices env x kind = Some env' ->
  aliases_carried (Meet_env.typing_env env) (Meet_env.typing_env env').
Proof.
  unfold define_in_types, Meet_env.add_definition. intros Hdefine.
  destruct (define_again choices || _).
  - cbn [Typing_env.add_definition] in Hdefine. injection Hdefine as <-.
    cbn [Meet_env.typing_env Meet_env.with_typing_env].
    exact (add_variable_definition_carried _ x kind Name_mode.in_types).
  - injection Hdefine as <-. apply aliases_carried_refl.
Qed.

(* The four functions of [Meet_env] that a step of the meet calls. *)
Lemma meet_env_functions_aliases_carried :
  MeetStepCarried.meet_env_functions_R aliases_carried.
Proof.
  intros mh Hmh.
  assert (Hin : meet_in aliases_carried mh) by exact Hmh.
  refine (conj _ (conj _ (conj _ _))).
  - intros env env' n ty H.
    apply (add_equation_strict_in aliases_carried may_be_aliased)
      with (mh := mh) in H;
      [ exact H | at_aliases_carried Hin .. ].
  - intros env env' extension H.
    apply (add_env_extension_strict_in aliases_carried may_be_aliased)
      with (mh := mh) in H;
      [ exact H | at_aliases_carried Hin .. ].
  - intros env env' s1 s2 H.
    apply (add_alias_in aliases_carried may_be_aliased) with (mh := mh) in H;
      [ exact H | at_aliases_carried Hin .. ].
  - intros env env' t1 t2 r H.
    apply (meet_type_in aliases_carried may_be_aliased) with (mh := mh) in H;
      [ exact H | at_aliases_carried Hin .. ].
Qed.

(* ======================================================================== *)
(* The meet of expanded types, for a join that carries the aliases          *)
(* ======================================================================== *)

(* One step of the meet of expanded types, for any choices. *)
Theorem meet_expanded_head_step_aliases_carried (join : join_scoped_envs)
    (choices : meet_choices) (mh_rec : meet_expanded_head) :
  MeetStepCarried.join_carries aliases_carried join mh_rec ->
  meet_in aliases_carried mh_rec ->
  meet_in aliases_carried (meet_expanded_head_step join choices mh_rec).
Proof.
  exact (MeetStepCarried.meet_expanded_head_step_keeps_carried_where
           aliases_carried aliases_carried_refl aliases_carried_trans
           aliases_carried_assume aliases_carried_increment_scope choices
           (define_in_types_aliases_carried choices)
           meet_env_functions_aliases_carried join mh_rec).
Qed.

(* What is asked of the join inside the meet. *)
Definition join_aliases_carried (join : join_scoped_envs) : Prop :=
  forall mh : meet_expanded_head,
    meet_in aliases_carried mh ->
    MeetStepCarried.join_carries aliases_carried join mh.

(* With such a join inside the meet, every answer of the meet of
   expanded types has [aliases_carried], at every fuel. *)
Theorem aliases_carried_at_every_fuel (join : join_scoped_envs)
    (choices : meet_choices) :
  join_aliases_carried join ->
  forall fuel : nat,
    meet_in aliases_carried (Meet.meet_expanded_head join choices fuel).
Proof.
  intros Hjoin fuel. induction fuel as [ | fuel IH].
  - intros menv menv' e1 e2 r H. discriminate H.
  - exact (meet_expanded_head_step_aliases_carried join choices _
             (Hjoin _ IH) IH).
Qed.

(* ======================================================================== *)
(* The model's n-way join                                                   *)
(* ======================================================================== *)

Theorem model_join_aliases_carried (join_choices : Join_env.choices)
    (join_depth : nat) (fuel : fuels) :
  join_aliases_carried (model_join_scoped_envs join_choices join_depth fuel).
Proof.
  intros mh Hmh cut_after initial_env result scoped_envs _ _ Hjoin.
  unfold model_join_scoped_envs, Join_env.cut_and_n_way_join in Hjoin.
  cbv zeta in Hjoin.
  destruct (Join_env.cut_for_joins _ _) as [envs | ];
    [ | discriminate Hjoin ].
  cbn [Join_env.names_to_avoid meet_env_functions] in Hjoin.
  destruct (Join_env.cut_and_n_way_join0 _ _ _ _ _ _ _ _ _ _)
    as [[[target definitions] names] | ] eqn:Hjoin0;
    [ | discriminate Hjoin ].
  injection Hjoin as <-.
  exact (join0_related aliases_carried aliases_carried_refl
           aliases_carried_trans add_variable_definition_carried
           aliases_carried_make_bottom mh
           (add_env_extension_aliases_carried mh Hmh) _ _ _ _ _ _ _ _ _ _ _
           Hjoin0).
Qed.

(* The premise of AliasesCarried.v, of the model's meet with its n-way
   join inside. *)
Theorem n_way_meet_aliases_carried (join_choices : Join_env.choices)
    (choices : meet_choices) (join_depth : nat) (fuel : fuels) :
  forall meet_fuel : nat,
    meet_in aliases_carried
      (Meet.meet_expanded_head
         (model_join_scoped_envs join_choices join_depth fuel) choices
         meet_fuel).
Proof.
  exact (aliases_carried_at_every_fuel _ choices
           (model_join_aliases_carried join_choices join_depth fuel)).
Qed.

(* ======================================================================== *)
(* The two laws                                                             *)
(* ======================================================================== *)

Theorem n_way_alias_made (A : Type) (join_choices : Join_env.choices)
    (choices : meet_choices) (join_depth : nat) (fuel : fuels)
    (target_width : Contract.width) :
  Contract.law_alias_made
    (n_way_functions A join_choices choices join_depth fuel target_width)
    (n_way_meaning A join_choices choices join_depth fuel target_width).
Proof.
  exact (n_way_alias_made_where_carried A join_choices choices join_depth
           fuel target_width
           (n_way_meet_aliases_carried join_choices choices join_depth fuel
              (fuel_of_meet fuel))).
Qed.

Theorem n_way_call_keeps_equal (A : Type) (join_choices : Join_env.choices)
    (choices : meet_choices) (join_depth : nat) (fuel : fuels)
    (target_width : Contract.width) :
  Contract.law_call_keeps_equal
    (n_way_functions A join_choices choices join_depth fuel target_width)
    (n_way_meaning A join_choices choices join_depth fuel target_width).
Proof.
  exact (n_way_call_keeps_equal_where_carried A join_choices choices
           join_depth fuel target_width
           (n_way_meet_aliases_carried join_choices choices join_depth fuel
              (fuel_of_meet fuel))).
Qed.

(* ======================================================================== *)
(* The meaning [nway_meaning], and the record of the second class           *)
(* ======================================================================== *)

(* [nway_meaning] is the Model's meaning but for what is plain and what
   is mild; the two laws read neither. *)
Theorem nway_alias_made (A : Type) (join_choices : Join_env.choices)
    (join_depth : nat) (fuel : fuels) (target_width : Contract.width) :
  Contract.law_alias_made
    (nway_functions A join_choices join_depth fuel target_width)
    (nway_meaning A join_choices join_depth fuel target_width).
Proof.
  exact (alias_made_where_carried (nway_join join_choices join_depth fuel)
           only_get_tag_of_blocks (fuel_of_meet fuel)
           (n_way_meet_aliases_carried join_choices only_get_tag_of_blocks
              join_depth fuel (fuel_of_meet fuel))
           A join_choices join_depth fuel target_width).
Qed.

Theorem nway_call_keeps_equal (A : Type) (join_choices : Join_env.choices)
    (join_depth : nat) (fuel : fuels) (target_width : Contract.width) :
  Contract.law_call_keeps_equal
    (nway_functions A join_choices join_depth fuel target_width)
    (nway_meaning A join_choices join_depth fuel target_width).
Proof.
  intros te te' Hfits Hstep.
  exact (n_way_call_keeps_equal A join_choices only_get_tag_of_blocks
           join_depth fuel target_width te te' Hfits
           (call_step_of_the_model A join_choices join_depth fuel
              target_width te te' Hstep)).
Qed.

(* THE RECORD OF THE SECOND CLASS, with no premise. *)
Theorem nway_model_has_the_second_class (A : Type)
    (join_choices : Join_env.choices) (join_depth : nat) (fuel : fuels)
    (target_width : Contract.width) :
  Contract.second_class_slice
    (nway_functions A join_choices join_depth fuel target_width)
    (nway_meaning A join_choices join_depth fuel target_width).
Proof.
  exact (nway_model_has_the_second_class_under_two A join_choices join_depth
           fuel target_width
           (nway_alias_made A join_choices join_depth fuel target_width)
           (nway_call_keeps_equal A join_choices join_depth fuel
              target_width)).
Qed.
