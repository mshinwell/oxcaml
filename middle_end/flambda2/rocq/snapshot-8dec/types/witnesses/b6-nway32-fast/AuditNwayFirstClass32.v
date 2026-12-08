From Stdlib Require Import ZArith List Bool.
From OxCamlFlambda2Types Require Import FlambdaJoinEnv FlambdaJoinMeet
  TypesContractDraft32Spec TypesContractDraft32Model PassedCarriedNWay
  NwayFirstClass BinderMeetLaw UntypedEquationLaw NwayFirstClassNoPremise.

(* 1 *)
Check (nway_start
  : forall (A : Type) (join_choices : Join_env.choices)
      (join_depth : nat) (fuel : fuels)
      (target_width : Contract.width),
      Contract.law_start
        (nway_functions A join_choices join_depth fuel target_width)
        (nway_meaning A join_choices join_depth fuel target_width)).
Print Assumptions nway_start.
(* 2 *)
Check (nway_create_returns
  : forall (A : Type) (join_choices : Join_env.choices)
      (join_depth : nat) (fuel : fuels)
      (target_width : Contract.width),
      Contract.law_create_returns
        (nway_functions A join_choices join_depth fuel target_width)).
Print Assumptions nway_create_returns.
(* 3 *)
Check (nway_create
  : forall (A : Type) (join_choices : Join_env.choices)
      (join_depth : nat) (fuel : fuels)
      (target_width : Contract.width),
      Contract.law_create
        (nway_functions A join_choices join_depth fuel target_width)
        (nway_meaning A join_choices join_depth fuel target_width)).
Print Assumptions nway_create.
(* 4 *)
Check (nway_bottom
  : forall (A : Type) (join_choices : Join_env.choices)
      (join_depth : nat) (fuel : fuels)
      (target_width : Contract.width),
      Contract.law_bottom
        (nway_functions A join_choices join_depth fuel target_width)
        (nway_meaning A join_choices join_depth fuel target_width)).
Print Assumptions nway_bottom.
(* 5 *)
Check (nway_alias_type_of
  : forall (A : Type) (join_choices : Join_env.choices)
      (join_depth : nat) (fuel : fuels)
      (target_width : Contract.width),
      Contract.law_alias_type_of
        (nway_functions A join_choices join_depth fuel target_width)
        (nway_meaning A join_choices join_depth fuel target_width)).
Print Assumptions nway_alias_type_of.
(* 6 *)
Check (nway_these_tagged_immediates
  : forall (A : Type) (join_choices : Join_env.choices)
      (join_depth : nat) (fuel : fuels)
      (target_width : Contract.width),
      Contract.law_these_tagged_immediates
        (nway_functions A join_choices join_depth fuel target_width)
        (nway_meaning A join_choices join_depth fuel target_width)).
Print Assumptions nway_these_tagged_immediates.
(* 7 *)
Check (nway_any_tagged_immediate
  : forall (A : Type) (join_choices : Join_env.choices)
      (join_depth : nat) (fuel : fuels)
      (target_width : Contract.width),
      Contract.law_any_tagged_immediate
        (nway_functions A join_choices join_depth fuel target_width)
        (nway_meaning A join_choices join_depth fuel target_width)).
Print Assumptions nway_any_tagged_immediate.
(* 8 *)
Check (nway_these_naked_immediates
  : forall (A : Type) (join_choices : Join_env.choices)
      (join_depth : nat) (fuel : fuels)
      (target_width : Contract.width),
      Contract.law_these_naked_immediates
        (nway_functions A join_choices join_depth fuel target_width)
        (nway_meaning A join_choices join_depth fuel target_width)).
Print Assumptions nway_these_naked_immediates.
(* 9 *)
Check (nway_unknown_with_subkind
  : forall (A : Type) (join_choices : Join_env.choices)
      (join_depth : nat) (fuel : fuels)
      (target_width : Contract.width),
      Contract.law_unknown_with_subkind
        (nway_functions A join_choices join_depth fuel target_width)
        (nway_meaning A join_choices join_depth fuel target_width)).
Print Assumptions nway_unknown_with_subkind.
(* 10 *)
Check (nway_creators_usable
  : forall (A : Type) (join_choices : Join_env.choices)
      (join_depth : nat) (fuel : fuels)
      (target_width : Contract.width),
      Contract.law_creators_usable
        (nway_functions A join_choices join_depth fuel target_width)
        (nway_meaning A join_choices join_depth fuel target_width)).
Print Assumptions nway_creators_usable.
(* 11 *)
Check (nway_more_creators_usable
  : forall (A : Type) (join_choices : Join_env.choices)
      (join_depth : nat) (fuel : fuels)
      (target_width : Contract.width),
      Contract.law_more_creators_usable
        (nway_functions A join_choices join_depth fuel target_width)
        (nway_meaning A join_choices join_depth fuel target_width)).
Print Assumptions nway_more_creators_usable.
(* 12 *)
Check (nway_kind
  : forall (A : Type) (join_choices : Join_env.choices)
      (join_depth : nat) (fuel : fuels)
      (target_width : Contract.width),
      Contract.law_kind
        (nway_functions A join_choices join_depth fuel target_width)
        (nway_meaning A join_choices join_depth fuel target_width)).
Print Assumptions nway_kind.
(* 13 *)
Check (nway_kind_determined
  : forall (A : Type) (join_choices : Join_env.choices)
      (join_depth : nat) (fuel : fuels)
      (target_width : Contract.width),
      Contract.law_kind_determined
        (nway_functions A join_choices join_depth fuel target_width)).
Print Assumptions nway_kind_determined.
(* 14 *)
Check (nway_creators_kind
  : forall (A : Type) (join_choices : Join_env.choices)
      (join_depth : nat) (fuel : fuels)
      (target_width : Contract.width),
      Contract.law_creators_kind
        (nway_functions A join_choices join_depth fuel target_width)).
Print Assumptions nway_creators_kind.
(* 15 *)
Check (nway_more_creators_kind
  : forall (A : Type) (join_choices : Join_env.choices)
      (join_depth : nat) (fuel : fuels)
      (target_width : Contract.width),
      Contract.law_more_creators_kind
        (nway_functions A join_choices join_depth fuel target_width)).
Print Assumptions nway_more_creators_kind.
(* 16 *)
Check (nway_arity_of_list
  : forall (A : Type) (join_choices : Join_env.choices)
      (join_depth : nat) (fuel : fuels)
      (target_width : Contract.width),
      Contract.law_arity_of_list
        (nway_functions A join_choices join_depth fuel target_width)).
Print Assumptions nway_arity_of_list.
(* 17 *)
Check (nway_add_variable
  : forall (A : Type) (join_choices : Join_env.choices)
      (join_depth : nat) (fuel : fuels)
      (target_width : Contract.width),
      Contract.law_add_variable
        (nway_functions A join_choices join_depth fuel target_width)
        (nway_meaning A join_choices join_depth fuel target_width)).
Print Assumptions nway_add_variable.
(* 18 *)
Check (nway_add_symbol_definition
  : forall (A : Type) (join_choices : Join_env.choices)
      (join_depth : nat) (fuel : fuels)
      (target_width : Contract.width),
      Contract.law_add_symbol_definition
        (nway_functions A join_choices join_depth fuel target_width)
        (nway_meaning A join_choices join_depth fuel target_width)).
Print Assumptions nway_add_symbol_definition.
(* 19 *)
Check (nway_machine_width
  : forall (A : Type) (join_choices : Join_env.choices)
      (join_depth : nat) (fuel : fuels)
      (target_width : Contract.width),
      Contract.law_machine_width
        (nway_functions A join_choices join_depth fuel target_width)
        (nway_meaning A join_choices join_depth fuel target_width)).
Print Assumptions nway_machine_width.
(* 20 *)
Check (nway_find_kind
  : forall (A : Type) (join_choices : Join_env.choices)
      (join_depth : nat) (fuel : fuels)
      (target_width : Contract.width),
      Contract.law_find_kind
        (nway_functions A join_choices join_depth fuel target_width)
        (nway_meaning A join_choices join_depth fuel target_width)).
Print Assumptions nway_find_kind.
(* 21 *)
Check (nway_type_simple_in_term
  : forall (A : Type) (join_choices : Join_env.choices)
      (join_depth : nat) (fuel : fuels)
      (target_width : Contract.width),
      Contract.law_type_simple_in_term
        (nway_functions A join_choices join_depth fuel target_width)
        (nway_meaning A join_choices join_depth fuel target_width)).
Print Assumptions nway_type_simple_in_term.
(* 22 *)
Check (nway_add_equation_with_no_premise
  : forall (A : Type) (join_choices : Join_env.choices)
      (join_depth : nat) (fuel : fuels)
      (target_width : Contract.width),
      Contract.law_add_equation
        (nway_functions A join_choices join_depth fuel target_width)
        (nway_meaning A join_choices join_depth fuel target_width)).
Print Assumptions nway_add_equation_with_no_premise.
(* 23 *)
Check (nway_add_equation_keeps
  : forall (A : Type) (join_choices : Join_env.choices)
      (join_depth : nat) (fuel : fuels)
      (target_width : Contract.width),
      Contract.law_add_equation_keeps
        (nway_functions A join_choices join_depth fuel target_width)
        (nway_meaning A join_choices join_depth fuel target_width)).
Print Assumptions nway_add_equation_keeps.
(* 24 *)
Check (nway_meet_with_no_premise
  : forall (A : Type) (join_choices : Join_env.choices)
      (join_depth : nat) (fuel : fuels)
      (target_width : Contract.width),
      Contract.law_meet
        (nway_functions A join_choices join_depth fuel target_width)
        (nway_meaning A join_choices join_depth fuel target_width)).
Print Assumptions nway_meet_with_no_premise.
(* 25 *)
Check (nway_meet_bottom_with_no_premise
  : forall (A : Type) (join_choices : Join_env.choices)
      (join_depth : nat) (fuel : fuels)
      (target_width : Contract.width),
      Contract.law_meet_bottom
        (nway_functions A join_choices join_depth fuel target_width)
        (nway_meaning A join_choices join_depth fuel target_width)).
Print Assumptions nway_meet_bottom_with_no_premise.
(* 26 *)
Check (nway_meet_keeps
  : forall (A : Type) (join_choices : Join_env.choices)
      (join_depth : nat) (fuel : fuels)
      (target_width : Contract.width),
      Contract.law_meet_keeps
        (nway_functions A join_choices join_depth fuel target_width)
        (nway_meaning A join_choices join_depth fuel target_width)).
Print Assumptions nway_meet_keeps.
(* 27 *)
Check (nway_meet_equals_tagged_immediates
  : forall (A : Type) (join_choices : Join_env.choices)
      (join_depth : nat) (fuel : fuels)
      (target_width : Contract.width),
      Contract.law_meet_equals_tagged_immediates
        (nway_functions A join_choices join_depth fuel target_width)
        (nway_meaning A join_choices join_depth fuel target_width)).
Print Assumptions nway_meet_equals_tagged_immediates.
(* 28 *)
Check (nway_admits_valid_statics
  : forall (A : Type) (join_choices : Join_env.choices)
      (join_depth : nat) (fuel : fuels)
      (target_width : Contract.width),
      Contract.law_admits_valid_statics
        (nway_functions A join_choices join_depth fuel target_width)
        (nway_meaning A join_choices join_depth fuel target_width)).
Print Assumptions nway_admits_valid_statics.
(* 29 *)
Check (nway_in_terms_known
  : forall (A : Type) (join_choices : Join_env.choices)
      (join_depth : nat) (fuel : fuels)
      (target_width : Contract.width),
      Contract.law_in_terms_known
        (nway_functions A join_choices join_depth fuel target_width)
        (nway_meaning A join_choices join_depth fuel target_width)).
Print Assumptions nway_in_terms_known.
(* 30 *)
Check (nway_create_in_terms
  : forall (A : Type) (join_choices : Join_env.choices)
      (join_depth : nat) (fuel : fuels)
      (target_width : Contract.width),
      Contract.law_create_in_terms
        (nway_functions A join_choices join_depth fuel target_width)
        (nway_meaning A join_choices join_depth fuel target_width)).
Print Assumptions nway_create_in_terms.
(* 31 *)
Check (nway_add_variable_in_terms
  : forall (A : Type) (join_choices : Join_env.choices)
      (join_depth : nat) (fuel : fuels)
      (target_width : Contract.width),
      Contract.law_add_variable_in_terms
        (nway_functions A join_choices join_depth fuel target_width)
        (nway_meaning A join_choices join_depth fuel target_width)).
Print Assumptions nway_add_variable_in_terms.
(* 32 *)
Check (nway_add_symbol_definition_in_terms
  : forall (A : Type) (join_choices : Join_env.choices)
      (join_depth : nat) (fuel : fuels)
      (target_width : Contract.width),
      Contract.law_add_symbol_definition_in_terms
        (nway_functions A join_choices join_depth fuel target_width)
        (nway_meaning A join_choices join_depth fuel target_width)).
Print Assumptions nway_add_symbol_definition_in_terms.
(* 33 *)
Check (nway_add_equation_in_terms
  : forall (A : Type) (join_choices : Join_env.choices)
      (join_depth : nat) (fuel : fuels)
      (target_width : Contract.width),
      Contract.law_add_equation_in_terms
        (nway_functions A join_choices join_depth fuel target_width)
        (nway_meaning A join_choices join_depth fuel target_width)).
Print Assumptions nway_add_equation_in_terms.
(* 34 *)
Check (nway_meet_in_terms
  : forall (A : Type) (join_choices : Join_env.choices)
      (join_depth : nat) (fuel : fuels)
      (target_width : Contract.width),
      Contract.law_meet_in_terms
        (nway_functions A join_choices join_depth fuel target_width)
        (nway_meaning A join_choices join_depth fuel target_width)).
Print Assumptions nway_meet_in_terms.
(* 35 *)
Check (nway_type_simple_in_term_in_terms
  : forall (A : Type) (join_choices : Join_env.choices)
      (join_depth : nat) (fuel : fuels)
      (target_width : Contract.width),
      Contract.law_type_simple_in_term_in_terms
        (nway_functions A join_choices join_depth fuel target_width)
        (nway_meaning A join_choices join_depth fuel target_width)).
Print Assumptions nway_type_simple_in_term_in_terms.
(* 36 *)
Check (nway_new_variable_equation_with_no_premise
  : forall (A : Type) (join_choices : Join_env.choices)
      (join_depth : nat) (fuel : fuels)
      (target_width : Contract.width),
      Contract.law_new_variable_equation
        (nway_functions A join_choices join_depth fuel target_width)
        (nway_meaning A join_choices join_depth fuel target_width)).
Print Assumptions nway_new_variable_equation_with_no_premise.
(* 37 *)
Check (nway_plain_mild
  : forall (A : Type) (join_choices : Join_env.choices)
      (join_depth : nat) (fuel : fuels)
      (target_width : Contract.width),
      Contract.law_plain_mild
        (nway_functions A join_choices join_depth fuel target_width)
        (nway_meaning A join_choices join_depth fuel target_width)).
Print Assumptions nway_plain_mild.
(* 38 *)
Check (nway_plain_creators
  : forall (A : Type) (join_choices : Join_env.choices)
      (join_depth : nat) (fuel : fuels)
      (target_width : Contract.width),
      Contract.law_plain_creators
        (nway_functions A join_choices join_depth fuel target_width)
        (nway_meaning A join_choices join_depth fuel target_width)).
Print Assumptions nway_plain_creators.
(* 39 *)
Check (nway_create_plain
  : forall (A : Type) (join_choices : Join_env.choices)
      (join_depth : nat) (fuel : fuels)
      (target_width : Contract.width),
      Contract.law_create_plain
        (nway_functions A join_choices join_depth fuel target_width)
        (nway_meaning A join_choices join_depth fuel target_width)).
Print Assumptions nway_create_plain.
(* 40 *)
Check (nway_plain_env_kept
  : forall (A : Type) (join_choices : Join_env.choices)
      (join_depth : nat) (fuel : fuels)
      (target_width : Contract.width),
      Contract.law_plain_env_kept
        (nway_functions A join_choices join_depth fuel target_width)
        (nway_meaning A join_choices join_depth fuel target_width)).
Print Assumptions nway_plain_env_kept.
(* 41 *)
Check (nway_add_equation_plain
  : forall (A : Type) (join_choices : Join_env.choices)
      (join_depth : nat) (fuel : fuels)
      (target_width : Contract.width),
      Contract.law_add_equation_plain
        (nway_functions A join_choices join_depth fuel target_width)
        (nway_meaning A join_choices join_depth fuel target_width)).
Print Assumptions nway_add_equation_plain.
(* 42 *)
Check (nway_meet_plain
  : forall (A : Type) (join_choices : Join_env.choices)
      (join_depth : nat) (fuel : fuels)
      (target_width : Contract.width),
      Contract.law_meet_plain
        (nway_functions A join_choices join_depth fuel target_width)
        (nway_meaning A join_choices join_depth fuel target_width)).
Print Assumptions nway_meet_plain.
(* 43 *)
Check (nway_meet_binder_states_nothing_with_no_premise
  : forall (A : Type) (join_choices : Join_env.choices)
      (join_depth : nat) (fuel : fuels)
      (target_width : Contract.width),
      Contract.law_meet_binder_states_nothing
        (nway_functions A join_choices join_depth fuel target_width)
        (nway_meaning A join_choices join_depth fuel target_width)).
Print Assumptions nway_meet_binder_states_nothing_with_no_premise.
(* 44 *)
Check (nway_untyped_equation_with_no_premise
  : forall (A : Type) (join_choices : Join_env.choices)
      (join_depth : nat) (fuel : fuels)
      (target_width : Contract.width),
      Contract.law_untyped_equation
        (nway_functions A join_choices join_depth fuel target_width)
        (nway_meaning A join_choices join_depth fuel target_width)).
Print Assumptions nway_untyped_equation_with_no_premise.
(* 45 *)
Check (nway_passed_over_made
  : forall (A : Type) (join_choices : Join_env.choices)
      (join_depth : nat) (fuel : fuels)
      (target_width : Contract.width),
      Contract.law_passed_over_made
        (nway_functions A join_choices join_depth fuel target_width)
        (nway_meaning A join_choices join_depth fuel target_width)).
Print Assumptions nway_passed_over_made.
(* 46 *)
Check (nway_call_keeps_passed_over
  : forall (A : Type) (join_choices : Join_env.choices)
      (join_depth : nat) (fuel : fuels)
      (target_width : Contract.width),
      Contract.law_call_keeps_passed_over
        (nway_functions A join_choices join_depth fuel target_width)
        (nway_meaning A join_choices join_depth fuel target_width)).
Print Assumptions nway_call_keeps_passed_over.
(* 47 *)
Check (nway_passed_over_not_answered
  : forall (A : Type) (join_choices : Join_env.choices)
      (join_depth : nat) (fuel : fuels)
      (target_width : Contract.width),
      Contract.law_passed_over_not_answered
        (nway_functions A join_choices join_depth fuel target_width)
        (nway_meaning A join_choices join_depth fuel target_width)).
Print Assumptions nway_passed_over_not_answered.
(* 48 *)
Check (nway_meet_one_kind
  : forall (A : Type) (join_choices : Join_env.choices)
      (join_depth : nat) (fuel : fuels)
      (target_width : Contract.width),
      Contract.law_meet_one_kind
        (nway_functions A join_choices join_depth fuel target_width)
        (nway_meaning A join_choices join_depth fuel target_width)).
Print Assumptions nway_meet_one_kind.
(* 49 *)
Check (nway_meet_ok_one_kind
  : forall (A : Type) (join_choices : Join_env.choices)
      (join_depth : nat) (fuel : fuels)
      (target_width : Contract.width),
      Contract.law_meet_ok_one_kind
        (nway_functions A join_choices join_depth fuel target_width)).
Print Assumptions nway_meet_ok_one_kind.
(* 50 *)
Check (nway_type_simple_in_term_alias
  : forall (A : Type) (join_choices : Join_env.choices)
      (join_depth : nat) (fuel : fuels)
      (target_width : Contract.width),
      Contract.law_type_simple_in_term_alias
        (nway_functions A join_choices join_depth fuel target_width)
        (nway_meaning A join_choices join_depth fuel target_width)).
Print Assumptions nway_type_simple_in_term_alias.
(* 51 *)
Check (nway_kind_returns
  : forall (A : Type) (join_choices : Join_env.choices)
      (join_depth : nat) (fuel : fuels)
      (target_width : Contract.width),
      Contract.law_kind_returns
        (nway_functions A join_choices join_depth fuel target_width)).
Print Assumptions nway_kind_returns.
(* 52 *)
Check (nway_machine_width_returns
  : forall (A : Type) (join_choices : Join_env.choices)
      (join_depth : nat) (fuel : fuels)
      (target_width : Contract.width),
      Contract.law_machine_width_returns
        (nway_functions A join_choices join_depth fuel target_width)).
Print Assumptions nway_machine_width_returns.
(* 53 *)
Check (nway_create_at
  : forall (A : Type) (join_choices : Join_env.choices)
      (join_depth : nat) (fuel : fuels)
      (target_width : Contract.width),
      Contract.law_create_at
        (nway_functions A join_choices join_depth fuel target_width)
        (nway_meaning A join_choices join_depth fuel target_width)).
Print Assumptions nway_create_at.
(* 54 *)
Check (nway_create_at_width
  : forall (A : Type) (join_choices : Join_env.choices)
      (join_depth : nat) (fuel : fuels)
      (target_width : Contract.width),
      Contract.law_create_at_width
        (nway_functions A join_choices join_depth fuel target_width)).
Print Assumptions nway_create_at_width.
(* 55 *)
Check (nway_find_kind_stored
  : forall (A : Type) (join_choices : Join_env.choices)
      (join_depth : nat) (fuel : fuels)
      (target_width : Contract.width),
      Contract.law_find_kind_stored
        (nway_functions A join_choices join_depth fuel target_width)
        (nway_meaning A join_choices join_depth fuel target_width)).
Print Assumptions nway_find_kind_stored.
(* 56 *)
Check (nway_in_terms_stored
  : forall (A : Type) (join_choices : Join_env.choices)
      (join_depth : nat) (fuel : fuels)
      (target_width : Contract.width),
      Contract.law_in_terms_stored
        (nway_functions A join_choices join_depth fuel target_width)
        (nway_meaning A join_choices join_depth fuel target_width)).
Print Assumptions nway_in_terms_stored.
(* 57 *)
Check (nway_meet_shape
  : forall (A : Type) (join_choices : Join_env.choices)
      (join_depth : nat) (fuel : fuels)
      (target_width : Contract.width),
      Contract.law_meet_shape
        (nway_functions A join_choices join_depth fuel target_width)).
Print Assumptions nway_meet_shape.
(* 58 *)
Check (nway_tagged_immediate_alias_to
  : forall (A : Type) (join_choices : Join_env.choices)
      (join_depth : nat) (fuel : fuels)
      (target_width : Contract.width),
      Contract.law_tagged_immediate_alias_to
        (nway_functions A join_choices join_depth fuel target_width)
        (nway_meaning A join_choices join_depth fuel target_width)).
Print Assumptions nway_tagged_immediate_alias_to.
(* 59 *)
Check (nway_tagged_immediate_alias_to_kind
  : forall (A : Type) (join_choices : Join_env.choices)
      (join_depth : nat) (fuel : fuels)
      (target_width : Contract.width),
      Contract.law_tagged_immediate_alias_to_kind
        (nway_functions A join_choices join_depth fuel target_width)).
Print Assumptions nway_tagged_immediate_alias_to_kind.
(* 60 *)
Check (nway_tagged_immediate_alias_to_usable
  : forall (A : Type) (join_choices : Join_env.choices)
      (join_depth : nat) (fuel : fuels)
      (target_width : Contract.width),
      Contract.law_tagged_immediate_alias_to_usable
        (nway_functions A join_choices join_depth fuel target_width)
        (nway_meaning A join_choices join_depth fuel target_width)).
Print Assumptions nway_tagged_immediate_alias_to_usable.
(* 61 *)
Check (nway_tagged_immediate_alias_to_plain
  : forall (A : Type) (join_choices : Join_env.choices)
      (join_depth : nat) (fuel : fuels)
      (target_width : Contract.width),
      Contract.law_tagged_immediate_alias_to_plain
        (nway_functions A join_choices join_depth fuel target_width)
        (nway_meaning A join_choices join_depth fuel target_width)).
Print Assumptions nway_tagged_immediate_alias_to_plain.
(* 62 *)
Check (nway_tag_immediate
  : forall (A : Type) (join_choices : Join_env.choices)
      (join_depth : nat) (fuel : fuels)
      (target_width : Contract.width),
      Contract.law_tag_immediate
        (nway_functions A join_choices join_depth fuel target_width)
        (nway_meaning A join_choices join_depth fuel target_width)).
Print Assumptions nway_tag_immediate.
(* 63 *)
Check (nway_tag_immediate_kind
  : forall (A : Type) (join_choices : Join_env.choices)
      (join_depth : nat) (fuel : fuels)
      (target_width : Contract.width),
      Contract.law_tag_immediate_kind
        (nway_functions A join_choices join_depth fuel target_width)).
Print Assumptions nway_tag_immediate_kind.
(* 64 *)
Check (nway_tag_immediate_usable
  : forall (A : Type) (join_choices : Join_env.choices)
      (join_depth : nat) (fuel : fuels)
      (target_width : Contract.width),
      Contract.law_tag_immediate_usable
        (nway_functions A join_choices join_depth fuel target_width)
        (nway_meaning A join_choices join_depth fuel target_width)).
Print Assumptions nway_tag_immediate_usable.
(* 65 *)
Check (nway_tag_immediate_plain
  : forall (A : Type) (join_choices : Join_env.choices)
      (join_depth : nat) (fuel : fuels)
      (target_width : Contract.width),
      Contract.law_tag_immediate_plain
        (nway_functions A join_choices join_depth fuel target_width)
        (nway_meaning A join_choices join_depth fuel target_width)).
Print Assumptions nway_tag_immediate_plain.
(* 66 *)
Check (nway_agree_quiet
  : forall (A : Type) (join_choices : Join_env.choices)
      (join_depth : nat) (fuel : fuels)
      (target_width : Contract.width),
      Contract.law_agree_quiet
        (nway_functions A join_choices join_depth fuel target_width)
        (nway_meaning A join_choices join_depth fuel target_width)).
Print Assumptions nway_agree_quiet.
(* The record, the two premises of B2S's files that are
   proved, the witness beside, the functions, the width of the
   meaning, and the laws of the resolver. *)
Print Assumptions nway_model_has_the_first_class_with_no_premise.
Print Assumptions nway_binder_meet_agrees.
Print Assumptions nway_untyped_equation_agrees.
Print Assumptions beside_laws.
Print Assumptions nway_functions_are_those_of_the_model.
Print Assumptions nway_target_width.
Print Assumptions nway_quiet_slice.
Check nway_model_has_the_first_class_with_no_premise.
Check nway_target_width.
Check nway_quiet_slice.
(* The guarded record of the first class, and the premise of its
   guarded laws. *)
Print Assumptions nway_model_has_the_guarded_first_class.
Print Assumptions nway_resolves_nothing.
Check nway_model_has_the_guarded_first_class.
Check nway_resolves_nothing.
