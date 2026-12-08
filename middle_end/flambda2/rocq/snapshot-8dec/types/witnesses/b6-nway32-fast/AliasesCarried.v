(* The two laws of the aliases, for a meet of which every answer has
   [aliases_carried]: one premise in the place of a steady meet.

   [aliases_carried] (HoldsAliasedMeet.v) is the relation of a call
   that keeps the invariant [defined_known], the consistency of the
   aliases and what is held aliased. A call that defines a variable
   has it; such a call is not steady. The Model file of the witness
   proves the two laws of the aliases ([law_alias_made],
   [law_call_keeps_equal]) from [aliased_at_every_fuel], which asks
   that every answer of the meet of expanded types is steady. The
   model's meet with its n-way join inside is not steady: that join
   makes variables.

   This file proves the two laws from less. THE PREMISE is, for a join
   inside the meet, choices and a fuel:
     meet_in aliases_carried (Meet.meet_expanded_head join choices fuel)
   Every answer of the meet of expanded types has [aliases_carried]
   from the environment given.

   - [alias_made_where_carried] and [call_keeps_equal_where_carried]:
     under the premise, the model's library with that join, those
     choices and that fuel has [law_alias_made] and
     [law_call_keeps_equal], for every type of identifiers of uses,
     test for recovering relations, depth and fuel of the join at a
     join point, and width.
   - [n_way_alias_made_where_carried] and
     [n_way_call_keeps_equal_where_carried]: the case of the model's
     n-way join inside the meet ([n_way_functions] and [n_way_meaning]
     of the Model file).
   - [add_equation_aliases_carried], and the same for
     [add_env_extension], the two relations and [Meet.meet]: under the
     premise, each call has [aliases_carried].
   - [add_equation_alias_made_where_carried]: MADE. Under the premise,
     the equation of the alias type of a simple on a name answers an
     environment that holds the name and the simple aliased.
   - [join_point_aliases_carried]: the join at a join point has
     [aliases_carried] from the source to the answer, where every
     answer of the meet that it is given has it. Nothing is asked of
     the uses.

   The proofs are those of B6's HoldsAliasedMeet.v and
   HoldsAliasedJoin.v, with [aliases_carried] in the place of
   [steady_aliased]: the walk of MeetEnvSteady.v is for any relation,
   and those proofs read the relation of the walk only through its
   part [aliases_kept]. The pattern is B6's PassedCarried.v.

   The premise is not proved here of the model's meet with its n-way
   join inside: AliasesCarriedNWay.v.

   This file follows no file of the compiler. Nothing here is in the
   tree. *)

From Stdlib Require Import ZArith List Bool PeanoNat.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList OxCamlOption.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaContainerTypesSpec FlambdaSemanticsSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaBindingTime FlambdaEnvAliases FlambdaEnvAliasesSpec
  FlambdaEnvAliasesProofs FlambdaCodeAgeRelation FlambdaTypingEnv
  FlambdaTypingEnvSpec FlambdaTypingEnvInvariantSpec
  FlambdaTypingEnvInvariantProofs FlambdaJoinEnv FlambdaJoinSpec
  FlambdaJoinEnvSpec FlambdaMeetGrammar FlambdaExpandHead FlambdaMeetEnv
  FlambdaMeet FlambdaMeetSpec FlambdaJoinMeet FlambdaJoinMeetSpec
  MeetSteadyInterface1 MeetEnvSteady MeetStepSteady HoldsAliased
  HoldsAliasedMeet HoldsAliasedJoin TypesContractDraft32Spec
  TypesContractDraft32Model.
Import ListNotations.

(* ======================================================================== *)
(* The steps of a typing environment                                        *)
(* ======================================================================== *)

Lemma aliases_carried_replace_equation (tenv : Typing_env.t) (n : name)
    (ty : flambda_type) :
  aliases_carried tenv (Typing_env.replace_equation tenv n ty).
Proof.
  exact (steady_aliased_carried _ _
           (steady_aliased_replace_equation tenv n ty)).
Qed.

Lemma aliases_carried_make_bottom (tenv : Typing_env.t) :
  aliases_carried tenv (Typing_env.make_bottom tenv).
Proof.
  exact (steady_aliased_carried _ _ (steady_aliased_make_bottom tenv)).
Qed.

Lemma aliases_carried_add_alias (tenv : Typing_env.t) (c1 c2 : simple)
    (result : Typing_env.add_alias_result) :
  Typing_env.add_alias tenv c1 c2 = Some (Ok result) ->
  may_be_aliased tenv c1 ->
  may_be_aliased tenv c2 ->
  aliases_carried tenv (Typing_env.add_alias_result_t result).
Proof.
  intros Hadd Hc1 Hc2.
  exact (steady_aliased_carried _ _
           (steady_aliased_add_alias tenv c1 c2 result Hadd Hc1 Hc2)).
Qed.

Lemma aliases_carried_increment_scope (tenv : Typing_env.t) :
  aliases_carried tenv (Typing_env.increment_scope tenv).
Proof.
  exact (steady_aliased_carried _ _ (steady_aliased_increment_scope tenv)).
Qed.

Lemma aliases_carried_assume (tenv tenv' : Typing_env.t) :
  (defined_known tenv -> aliases_carried tenv tenv') ->
  aliases_carried tenv tenv'.
Proof. intros H Hknown. exact (H Hknown Hknown). Qed.

(* A premise of a lemma of the walk of MeetEnvSteady.v, at
   [aliases_carried] and [may_be_aliased]. *)
Ltac at_aliases_carried Hin :=
  first
    [ exact Hin
    | exact aliases_carried_refl
    | exact aliases_carried_trans
    | exact aliases_carried_replace_equation
    | exact aliases_carried_make_bottom
    | exact aliases_carried_add_alias
    | exact canonical_may_be_aliased
    | exact const_may_be_aliased
    | exact is_canonical_may_be_aliased
    | exact in_types_may_be_aliased ].

(* From an environment that has the invariant, a call that has
   [aliases_carried] keeps what the environment holds aliased. *)
Lemma aliases_carried_keeps (tenv tenv' : Typing_env.t) :
  typing_env_invariant tenv ->
  aliases_carried tenv tenv' ->
  keeps_aliased tenv tenv'.
Proof.
  intros Hinvariant H.
  destruct (H (invariant_defined_known tenv Hinvariant)) as [_ Hkept].
  exact (proj2 (Hkept (proj1 (proj2 (proj2 (invariant_parts tenv
                                              Hinvariant)))))).
Qed.

(* ======================================================================== *)
(* The join at a join point                                                 *)
(* ======================================================================== *)

Section Joins.

(* The meet of expanded types that the last phase of a join is given. *)
Variable mh : meet_expanded_head.

Hypothesis mh_in : meet_in aliases_carried mh.

Lemma add_env_extension_aliases_carried (menv menv' : Meet_env.t)
    (extension : env_extension) :
  Meet_env.add_env_extension menv extension mh = Some menv' ->
  aliases_carried (Meet_env.typing_env menv) (Meet_env.typing_env menv').
Proof.
  intros H.
  apply (add_env_extension_in aliases_carried may_be_aliased) with (mh := mh)
    in H;
    [ exact H | at_aliases_carried mh_in .. ].
Qed.

(* The join at a join point: [join_aliases_carried] of
   HoldsAliasedJoin.v, from [aliases_carried] of the meet given in the
   place of [steady_aliased]. *)
Theorem join_point_aliases_carried (A : Type)
    (join_choices : Join_env.choices) (join_depth : nat) (fuel : fuels)
    (avoid : list variable) (inputs : join_inputs A) (target : Typing_env.t)
    (analysis : Analysis.t A) :
  model_join_with join_choices join_depth fuel mh avoid inputs
  = Some (target, analysis) ->
  aliases_carried (source inputs) target.
Proof.
  exact (join_related aliases_carried aliases_carried_refl
           aliases_carried_trans add_variable_definition_carried
           aliases_carried_make_bottom mh add_env_extension_aliases_carried A
           join_choices join_depth fuel avoid inputs target analysis).
Qed.

End Joins.

(* ======================================================================== *)
(* The functions that Simplify calls                                        *)
(* ======================================================================== *)

Section Calls.

Variable join : join_scoped_envs.
Variable choices : meet_choices.
Variable fuel : nat.

Let mh : meet_expanded_head := Meet.meet_expanded_head join choices fuel.

(* THE PREMISE: every answer of the meet of expanded types, at this
   fuel, has [aliases_carried] from the environment given. *)
Hypothesis mh_in : meet_in aliases_carried mh.

Lemma use_meet_env_aliases_carried (tenv tenv' : Typing_env.t)
    (f : Meet_env.t -> option Meet_env.t) :
  (forall env env' : Meet_env.t,
     f env = Some env' ->
     aliases_carried (Meet_env.typing_env env) (Meet_env.typing_env env')) ->
  Meet_env.use_meet_env tenv f = Some tenv' ->
  aliases_carried tenv tenv'.
Proof.
  unfold Meet_env.use_meet_env. intros Hf H.
  destruct (f (Meet_env.create tenv)) as [env' | ] eqn:Hcall;
    [ | discriminate H ].
  injection H as <-. exact (Hf _ _ Hcall).
Qed.

Theorem add_equation_aliases_carried (tenv tenv' : Typing_env.t) (n : name)
    (ty : flambda_type) :
  Flambda2_types.add_equation join choices fuel tenv n ty = Some tenv' ->
  aliases_carried tenv tenv'.
Proof.
  apply use_meet_env_aliases_carried. intros env env' H.
  apply (add_equation_in aliases_carried may_be_aliased) with (mh := mh)
    in H;
    [ exact H | at_aliases_carried mh_in .. ].
Qed.

Theorem add_env_extension_call_aliases_carried (tenv tenv' : Typing_env.t)
    (extension : env_extension) :
  Flambda2_types.add_env_extension join choices fuel tenv extension
  = Some tenv' ->
  aliases_carried tenv tenv'.
Proof.
  apply use_meet_env_aliases_carried. intros env env' H.
  exact (add_env_extension_aliases_carried mh mh_in _ _ _ H).
Qed.

Lemma add_relation_aliases_carried (tenv tenv' : Typing_env.t) (n : name)
    (scrutinee : simple) (name_ty : flambda_type)
    (scrutinee_head : variable -> head_of_kind_value) :
  Flambda2_types.add_relation join choices fuel tenv n scrutinee name_ty
    scrutinee_head
  = Some tenv' ->
  aliases_carried tenv tenv'.
Proof.
  apply use_meet_env_aliases_carried. intros env env' H. cbv beta in H.
  destruct (Meet_env.add_equation env n name_ty
              (Meet.meet_expanded_head join choices fuel))
    as [env1 | ] eqn:Hfirst; [ | discriminate H ].
  apply (add_equation_in aliases_carried may_be_aliased) with (mh := mh)
    in Hfirst;
    [ | at_aliases_carried mh_in .. ].
  destruct n as [var | sym].
  - apply (add_equation_on_simple_in aliases_carried may_be_aliased)
      with (mh := mh) in H;
      [ | at_aliases_carried mh_in .. ].
    exact (aliases_carried_trans _ _ _ Hfirst H).
  - injection H as <-. exact Hfirst.
Qed.

Theorem add_is_int_relation_aliases_carried (tenv tenv' : Typing_env.t)
    (n : name) (scrutinee : simple) :
  Flambda2_types.add_is_int_relation join choices fuel tenv n scrutinee
  = Some tenv' ->
  aliases_carried tenv tenv'.
Proof. apply add_relation_aliases_carried. Qed.

Theorem add_get_tag_relation_aliases_carried (tenv tenv' : Typing_env.t)
    (n : name) (scrutinee : simple) :
  Flambda2_types.add_get_tag_relation join choices fuel tenv n scrutinee
  = Some tenv' ->
  aliases_carried tenv tenv'.
Proof. apply add_relation_aliases_carried. Qed.

Theorem meet_aliases_carried (tenv tenv' : Typing_env.t)
    (t1 t2 ty : flambda_type) :
  Meet.meet join choices fuel tenv t1 t2 = Some (Or_bottom.Ok (ty, tenv')) ->
  aliases_carried tenv tenv'.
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
  apply (meet_type_in aliases_carried may_be_aliased) with (mh := mh)
    in Hmeet;
    [ exact Hmeet | at_aliases_carried mh_in .. ].
Qed.

(* MADE: a name is given the alias type of a simple; the environment
   answered holds the name and the simple aliased. The proof is that of
   [add_equation_alias_made_from] of HoldsAliasedMeet.v. *)
Theorem add_equation_alias_made_where_carried (tenv tenv' : Typing_env.t)
    (n : name) (k : flambda_kind) (a : simple) :
  defined_known tenv ->
  aliases_consistent (Typing_env.aliases tenv) ->
  Flambda2_types.add_equation join choices fuel tenv n (alias_type_of k a)
  = Some tenv' ->
  holds_aliased tenv' (simple_of_name n) a.
Proof.
  intros Hknown Hconsistent Hadd.
  unfold Flambda2_types.add_equation, Meet_env.use_meet_env in Hadd.
  destruct (Meet_env.add_equation (Meet_env.create tenv) n
              (alias_type_of k a) _) as [env' | ] eqn:Henv;
    [ | discriminate Hadd ].
  cbn in Hadd. injection Hadd as <-.
  unfold Meet_env.add_equation, Meet_env.bottom_on_exception in Henv.
  destruct (Meet_env.add_equation0 true _ _ _ _) as [[env0 | ] | ] eqn:H0;
    [ | | discriminate Henv ].
  2: { injection Henv as <-. left. reflexivity. }
  injection Henv as <-.
  unfold Meet_env.add_equation0, Meet_env.add_equation_on_simple0 in H0.
  cbn [Meet_env.typing_env Meet_env.create] in H0.
  assert (Halias : get_alias_opt (alias_type_of k a) = Some a).
  { destruct k as [ | [] | | ]; reflexivity. }
  rewrite Halias in H0.
  set (c1 :=
    Typing_env.get_canonical_simple_ignoring_name_mode tenv
      (simple_of_name n)) in H0.
  set (c2 := Typing_env.get_canonical_simple_ignoring_name_mode tenv a)
    in H0.
  unfold Meet_env.add_alias_between_canonicals in H0.
  destruct (simple_equal c1 c2) eqn:Hequal.
  { injection H0 as <-. right. cbn [Meet_env.typing_env Meet_env.create].
    unfold aliased. rewrite <- !get_canonical_simple.
    exact (proj1 (simple_equal_decides_equality c1 c2) Hequal). }
  cbn [Meet_env.typing_env Meet_env.create] in H0.
  destruct (Typing_env.add_alias tenv c1 c2) as [[ | result | ] | ]
    eqn:Hresult; [ | | discriminate H0 | discriminate H0 ].
  { exfalso. exact (add_alias_not_unknown tenv c1 c2 Hresult). }
  apply (record_demotion_in aliases_carried may_be_aliased)
    with (mh := Meet.meet_expanded_head join choices fuel) in H0;
    [ | at_aliases_carried mh_in .. ].
  cbn [Meet_env.typing_env Meet_env.with_typing_env] in H0.
  pose proof (aliases_carried_add_alias tenv c1 c2 result Hresult
                (canonical_may_be_aliased tenv (simple_of_name n))
                (canonical_may_be_aliased tenv a)) as Hstep.
  destruct (Hstep Hknown) as [Hknown1 Hkept1].
  destruct (Hkept1 Hconsistent) as [Hconsistent1 _].
  destruct (H0 Hknown1) as [_ Hkept0].
  destruct (Hkept0 Hconsistent1) as [_ Hkeeps].
  apply Hkeeps. right.
  destruct (add_alias_some tenv c1 c2 result Hresult)
    as (added & Hadded & ->).
  apply (add_aliased _ _ _ _ c1 c2 added (simple_of_name n) a Hconsistent
           (canonical_is_canonical tenv (simple_of_name n) Hconsistent)
           (canonical_is_canonical tenv a Hconsistent) Hadded).
  right. left.
  split; [ exact (aliased_canonical tenv (simple_of_name n) Hconsistent)
         | exact (aliased_canonical tenv a Hconsistent) ].
Qed.

(* THE TWO LAWS, under the premise. The model's library is with any
   join inside the meet and any choices. The first does not use the
   premise of the law on the classes. *)
Theorem alias_made_where_carried (A : Type)
    (join_choices : Join_env.choices) (join_depth : nat) (join_fuel : fuels)
    (target_width : Contract.width) :
  Contract.law_alias_made
    (model_functions join choices fuel A join_choices join_depth join_fuel
       target_width)
    (model_meaning join choices fuel A join_choices join_depth join_fuel
       target_width).
Proof.
  intros te te' n a k t Hfits _ Halias Hadd.
  cbn in Halias. injection Halias as <-.
  pose proof (proj1 Hfits) as Hinvariant.
  exact (add_equation_alias_made_where_carried te te' n k a
           (invariant_defined_known te Hinvariant)
           (proj1 (proj2 (proj2 (invariant_parts te Hinvariant)))) Hadd).
Qed.

Theorem call_keeps_equal_where_carried (A : Type)
    (join_choices : Join_env.choices) (join_depth : nat) (join_fuel : fuels)
    (target_width : Contract.width) :
  Contract.law_call_keeps_equal
    (model_functions join choices fuel A join_choices join_depth join_fuel
       target_width)
    (model_meaning join choices fuel A join_choices join_depth join_fuel
       target_width).
Proof.
  intros te0 te0' Hfits Hstep.
  pose proof (proj1 Hfits) as Hinvariant.
  destruct Hstep
    as [ te te' x k _ Hadd
       | te te' sym Hadd
       | te te' n t Hadd
       | te te' n scrutinee Hadd
       | te te' n scrutinee Hadd
       | te te' t1 t2 t Hcall
       | te te' equations Hcall
       | te te' cut_after us a _ Hcall ].
  - cbn in Hadd. injection Hadd as <-. intros s1 s2 Hequal.
    exact (proj2 (HoldsAliased.add_variable_definition_holds_aliased te x k
                    Name_mode.normal s1 s2) Hequal).
  - cbn in Hadd. injection Hadd as <-. intros s1 s2 Hequal.
    exact (proj2 (HoldsAliased.add_symbol_definition_holds_aliased te sym s1
                    s2) Hequal).
  - exact (aliases_carried_keeps _ _ Hinvariant
             (add_equation_aliases_carried te te' n t Hadd)).
  - exact (aliases_carried_keeps _ _ Hinvariant
             (add_get_tag_relation_aliases_carried te te' n scrutinee Hadd)).
  - exact (aliases_carried_keeps _ _ Hinvariant
             (add_is_int_relation_aliases_carried te te' n scrutinee Hadd)).
  - destruct (meet_call join choices fuel A join_choices join_depth
                join_fuel target_width te t1 t2 _ Hcall)
      as (r & Hmeet & Hr).
    destruct r as [[t' te''] | ]; cbn in Hr; [ | discriminate Hr ].
    injection Hr as <- <-.
    exact (aliases_carried_keeps _ _ Hinvariant
             (meet_aliases_carried te te'' t1 t2 t' Hmeet)).
  - exact (aliases_carried_keeps _ _ Hinvariant
             (add_env_extension_call_aliases_carried te te'
                (Env_extension equations) Hcall)).
  - exact (aliases_carried_keeps _ _ Hinvariant
             (join_point_aliases_carried mh mh_in A join_choices join_depth
                join_fuel (model_avoid A te us)
                (model_join_inputs A te cut_after us) te' a
                (join_call join choices fuel A join_choices join_depth
                   join_fuel target_width te te' cut_after us a Hcall))).
Qed.

End Calls.

(* The case of the model's n-way join inside the meet. *)
Theorem n_way_alias_made_where_carried (A : Type)
    (join_choices : Join_env.choices) (choices : meet_choices)
    (join_depth : nat) (fuel : fuels) (target_width : Contract.width) :
  meet_in aliases_carried
    (Meet.meet_expanded_head
       (model_join_scoped_envs join_choices join_depth fuel) choices
       (fuel_of_meet fuel)) ->
  Contract.law_alias_made
    (n_way_functions A join_choices choices join_depth fuel target_width)
    (n_way_meaning A join_choices choices join_depth fuel target_width).
Proof.
  intros Hmeet.
  exact (alias_made_where_carried
           (model_join_scoped_envs join_choices join_depth fuel) choices
           (fuel_of_meet fuel) Hmeet A join_choices join_depth fuel
           target_width).
Qed.

Theorem n_way_call_keeps_equal_where_carried (A : Type)
    (join_choices : Join_env.choices) (choices : meet_choices)
    (join_depth : nat) (fuel : fuels) (target_width : Contract.width) :
  meet_in aliases_carried
    (Meet.meet_expanded_head
       (model_join_scoped_envs join_choices join_depth fuel) choices
       (fuel_of_meet fuel)) ->
  Contract.law_call_keeps_equal
    (n_way_functions A join_choices choices join_depth fuel target_width)
    (n_way_meaning A join_choices choices join_depth fuel target_width).
Proof.
  intros Hmeet.
  exact (call_keeps_equal_where_carried
           (model_join_scoped_envs join_choices join_depth fuel) choices
           (fuel_of_meet fuel) Hmeet A join_choices join_depth fuel
           target_width).
Qed.
