(* The audit of AliasesCarried.v and AliasesCarriedNWay.v: the
   statements of the theorems for the n-way model, and what each
   theorem and lemma of the two files depends on. *)
From Stdlib Require Import ZArith List Bool.
From OxCamlFlambda2Types Require Import FlambdaJoinEnv FlambdaMeet
  FlambdaMeetChoicesSpec FlambdaJoinMeet HoldsAliasedMeet MeetEnvSteady
  TypesContractDraft30Spec TypesContractDraft30Model NwayFirstClass
  AliasesCarried AliasesCarriedNWay.

(* The premise of AliasesCarried.v, of the model's n-way join. *)
Check (n_way_meet_aliases_carried
  : forall (join_choices : Join_env.choices) (choices : meet_choices)
      (join_depth : nat) (fuel : fuels) (meet_fuel : nat),
      meet_in aliases_carried
        (Meet.meet_expanded_head
           (model_join_scoped_envs join_choices join_depth fuel) choices
           meet_fuel)).
Print Assumptions n_way_meet_aliases_carried.

(* The two laws, of the Model file's n-way record, for any choices. *)
Check (n_way_alias_made
  : forall (A : Type) (join_choices : Join_env.choices)
      (choices : meet_choices) (join_depth : nat) (fuel : fuels)
      (target_width : Contract.width),
      Contract.law_alias_made
        (n_way_functions A join_choices choices join_depth fuel
           target_width)
        (n_way_meaning A join_choices choices join_depth fuel
           target_width)).
Print Assumptions n_way_alias_made.
Check (n_way_call_keeps_equal
  : forall (A : Type) (join_choices : Join_env.choices)
      (choices : meet_choices) (join_depth : nat) (fuel : fuels)
      (target_width : Contract.width),
      Contract.law_call_keeps_equal
        (n_way_functions A join_choices choices join_depth fuel
           target_width)
        (n_way_meaning A join_choices choices join_depth fuel
           target_width)).
Print Assumptions n_way_call_keeps_equal.

(* The two laws, and the record of the second class, of the functions
   and the meaning of NwayFirstClass.v. *)
Check (nway_alias_made
  : forall (A : Type) (join_choices : Join_env.choices)
      (join_depth : nat) (fuel : fuels)
      (target_width : Contract.width),
      Contract.law_alias_made
        (nway_functions A join_choices join_depth fuel target_width)
        (nway_meaning A join_choices join_depth fuel target_width)).
Print Assumptions nway_alias_made.
Check (nway_call_keeps_equal
  : forall (A : Type) (join_choices : Join_env.choices)
      (join_depth : nat) (fuel : fuels)
      (target_width : Contract.width),
      Contract.law_call_keeps_equal
        (nway_functions A join_choices join_depth fuel target_width)
        (nway_meaning A join_choices join_depth fuel target_width)).
Print Assumptions nway_call_keeps_equal.
Check (nway_model_has_the_second_class
  : forall (A : Type) (join_choices : Join_env.choices)
      (join_depth : nat) (fuel : fuels)
      (target_width : Contract.width),
      Contract.second_class_slice
        (nway_functions A join_choices join_depth fuel target_width)
        (nway_meaning A join_choices join_depth fuel target_width)).
Print Assumptions nway_model_has_the_second_class.

(* The other theorems and lemmas of AliasesCarriedNWay.v. *)
Print Assumptions define_in_types_aliases_carried.
Print Assumptions meet_env_functions_aliases_carried.
Print Assumptions meet_expanded_head_step_aliases_carried.
Print Assumptions aliases_carried_at_every_fuel.
Print Assumptions model_join_aliases_carried.

(* AliasesCarried.v. *)
Check @alias_made_where_carried.
Print Assumptions alias_made_where_carried.
Check @call_keeps_equal_where_carried.
Print Assumptions call_keeps_equal_where_carried.
Print Assumptions n_way_alias_made_where_carried.
Print Assumptions n_way_call_keeps_equal_where_carried.
Print Assumptions aliases_carried_replace_equation.
Print Assumptions aliases_carried_make_bottom.
Print Assumptions aliases_carried_add_alias.
Print Assumptions aliases_carried_increment_scope.
Print Assumptions aliases_carried_assume.
Print Assumptions aliases_carried_keeps.
Print Assumptions add_env_extension_aliases_carried.
Print Assumptions join_point_aliases_carried.
Print Assumptions use_meet_env_aliases_carried.
Print Assumptions add_equation_aliases_carried.
Print Assumptions add_env_extension_call_aliases_carried.
Print Assumptions add_relation_aliases_carried.
Print Assumptions add_is_int_relation_aliases_carried.
Print Assumptions add_get_tag_relation_aliases_carried.
Print Assumptions meet_aliases_carried.
Print Assumptions add_equation_alias_made_where_carried.
