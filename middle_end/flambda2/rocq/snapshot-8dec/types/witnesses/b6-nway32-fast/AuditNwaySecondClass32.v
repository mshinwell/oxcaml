From Stdlib Require Import ZArith List Bool.
From OxCamlFlambda2Types Require Import FlambdaJoinEnv FlambdaJoinMeet
  TypesContractDraft32Spec TypesContractDraft32Model NwayFirstClass
  NwayFirstClassNoPremise NwaySecondClass.

(* 1 *)
Check (nway_admits_extended
  : forall (A : Type) (join_choices : Join_env.choices)
      (join_depth : nat) (fuel : fuels)
      (target_width : Contract.width),
      Contract.law_admits_extended
        (nway_functions A join_choices join_depth fuel target_width)
        (nway_meaning A join_choices join_depth fuel target_width)).
Print Assumptions nway_admits_extended.
(* 2 *)
Check (nway_stored_known
  : forall (A : Type) (join_choices : Join_env.choices)
      (join_depth : nat) (fuel : fuels)
      (target_width : Contract.width),
      Contract.law_stored_known
        (nway_functions A join_choices join_depth fuel target_width)
        (nway_meaning A join_choices join_depth fuel target_width)).
Print Assumptions nway_stored_known.
(* 3 *)
Check (nway_create_no_variable
  : forall (A : Type) (join_choices : Join_env.choices)
      (join_depth : nat) (fuel : fuels)
      (target_width : Contract.width),
      Contract.law_create_no_variable
        (nway_functions A join_choices join_depth fuel target_width)
        (nway_meaning A join_choices join_depth fuel target_width)).
Print Assumptions nway_create_no_variable.
(* 4 *)
Check (nway_add_variable_stores
  : forall (A : Type) (join_choices : Join_env.choices)
      (join_depth : nat) (fuel : fuels)
      (target_width : Contract.width),
      Contract.law_add_variable_stores
        (nway_functions A join_choices join_depth fuel target_width)
        (nway_meaning A join_choices join_depth fuel target_width)).
Print Assumptions nway_add_variable_stores.
(* 5 *)
Check (nway_add_symbol_definition_stores
  : forall (A : Type) (join_choices : Join_env.choices)
      (join_depth : nat) (fuel : fuels)
      (target_width : Contract.width),
      Contract.law_add_symbol_definition_stores
        (nway_functions A join_choices join_depth fuel target_width)
        (nway_meaning A join_choices join_depth fuel target_width)).
Print Assumptions nway_add_symbol_definition_stores.
(* 6 *)
Check (nway_add_env_extension_empty
  : forall (A : Type) (join_choices : Join_env.choices)
      (join_depth : nat) (fuel : fuels)
      (target_width : Contract.width),
      Contract.law_add_env_extension_empty
        (nway_functions A join_choices join_depth fuel target_width)
        (nway_meaning A join_choices join_depth fuel target_width)).
Print Assumptions nway_add_env_extension_empty.
(* 7 *)
Check (nway_type_simple_in_term_alias
  : forall (A : Type) (join_choices : Join_env.choices)
      (join_depth : nat) (fuel : fuels)
      (target_width : Contract.width),
      Contract.law_type_simple_in_term_alias
        (nway_functions A join_choices join_depth fuel target_width)
        (nway_meaning A join_choices join_depth fuel target_width)).
Print Assumptions nway_type_simple_in_term_alias.
(* 8 *)
Check (nway_this_naked_immediate
  : forall (A : Type) (join_choices : Join_env.choices)
      (join_depth : nat) (fuel : fuels)
      (target_width : Contract.width),
      Contract.law_this_naked_immediate
        (nway_functions A join_choices join_depth fuel target_width)).
Print Assumptions nway_this_naked_immediate.
(* 9 *)
Check (nway_add_variable_names
  : forall (A : Type) (join_choices : Join_env.choices)
      (join_depth : nat) (fuel : fuels)
      (target_width : Contract.width),
      Contract.law_add_variable_names
        (nway_functions A join_choices join_depth fuel target_width)
        (nway_meaning A join_choices join_depth fuel target_width)).
Print Assumptions nway_add_variable_names.
(* 10 *)
Check (nway_add_equation_symbols
  : forall (A : Type) (join_choices : Join_env.choices)
      (join_depth : nat) (fuel : fuels)
      (target_width : Contract.width),
      Contract.law_add_equation_symbols
        (nway_functions A join_choices join_depth fuel target_width)
        (nway_meaning A join_choices join_depth fuel target_width)).
Print Assumptions nway_add_equation_symbols.
(* 11 *)
Check (nway_meet_names
  : forall (A : Type) (join_choices : Join_env.choices)
      (join_depth : nat) (fuel : fuels)
      (target_width : Contract.width),
      Contract.law_meet_names
        (nway_functions A join_choices join_depth fuel target_width)
        (nway_meaning A join_choices join_depth fuel target_width)).
Print Assumptions nway_meet_names.
(* 12 *)
Check (nway_increment_scope
  : forall (A : Type) (join_choices : Join_env.choices)
      (join_depth : nat) (fuel : fuels)
      (target_width : Contract.width),
      Contract.law_increment_scope
        (nway_functions A join_choices join_depth fuel target_width)
        (nway_meaning A join_choices join_depth fuel target_width)).
Print Assumptions nway_increment_scope.
(* 13 *)
Check (nway_bump_current_level_scope
  : forall (A : Type) (join_choices : Join_env.choices)
      (join_depth : nat) (fuel : fuels)
      (target_width : Contract.width),
      Contract.law_bump_current_level_scope
        (nway_functions A join_choices join_depth fuel target_width)
        (nway_meaning A join_choices join_depth fuel target_width)).
Print Assumptions nway_bump_current_level_scope.
(* 14 *)
Check (nway_with_code_age_relation
  : forall (A : Type) (join_choices : Join_env.choices)
      (join_depth : nat) (fuel : fuels)
      (target_width : Contract.width),
      Contract.law_with_code_age_relation
        (nway_functions A join_choices join_depth fuel target_width)
        (nway_meaning A join_choices join_depth fuel target_width)).
Print Assumptions nway_with_code_age_relation.
(* 15 *)
Check (nway_add_definitions_of_params
  : forall (A : Type) (join_choices : Join_env.choices)
      (join_depth : nat) (fuel : fuels)
      (target_width : Contract.width),
      Contract.law_add_definitions_of_params
        (nway_functions A join_choices join_depth fuel target_width)).
Print Assumptions nway_add_definitions_of_params.
(* 16 *)
Check (nway_find_params
  : forall (A : Type) (join_choices : Join_env.choices)
      (join_depth : nat) (fuel : fuels)
      (target_width : Contract.width),
      Contract.law_find_params
        (nway_functions A join_choices join_depth fuel target_width)).
Print Assumptions nway_find_params.
(* 17 *)
Check (nway_add_env_extension
  : forall (A : Type) (join_choices : Join_env.choices)
      (join_depth : nat) (fuel : fuels)
      (target_width : Contract.width),
      Contract.law_add_env_extension
        (nway_functions A join_choices join_depth fuel target_width)
        (nway_meaning A join_choices join_depth fuel target_width)).
Print Assumptions nway_add_env_extension.
(* 18 *)
Check (nway_add_env_extension_keeps
  : forall (A : Type) (join_choices : Join_env.choices)
      (join_depth : nat) (fuel : fuels)
      (target_width : Contract.width),
      Contract.law_add_env_extension_keeps
        (nway_functions A join_choices join_depth fuel target_width)
        (nway_meaning A join_choices join_depth fuel target_width)).
Print Assumptions nway_add_env_extension_keeps.
(* 19 *)
Check (nway_get_canonical_simple
  : forall (A : Type) (join_choices : Join_env.choices)
      (join_depth : nat) (fuel : fuels)
      (target_width : Contract.width),
      Contract.law_get_canonical_simple
        (nway_functions A join_choices join_depth fuel target_width)
        (nway_meaning A join_choices join_depth fuel target_width)).
Print Assumptions nway_get_canonical_simple.
(* 20 *)
Check (nway_get_canonical_simple_in_terms
  : forall (A : Type) (join_choices : Join_env.choices)
      (join_depth : nat) (fuel : fuels)
      (target_width : Contract.width),
      Contract.law_get_canonical_simple_in_terms
        (nway_functions A join_choices join_depth fuel target_width)
        (nway_meaning A join_choices join_depth fuel target_width)).
Print Assumptions nway_get_canonical_simple_in_terms.
(* 21 *)
Check (nway_join_answers_analysis
  : forall (A : Type) (join_choices : Join_env.choices)
      (join_depth : nat) (fuel : fuels)
      (target_width : Contract.width),
      Contract.law_join_answers_analysis
        (nway_functions A join_choices join_depth fuel target_width)).
Print Assumptions nway_join_answers_analysis.
(* 22 *)
(* law_join: not proved here. *)
(* 23 *)
Check (nway_join_keeps
  : forall (A : Type) (join_choices : Join_env.choices)
      (join_depth : nat) (fuel : fuels)
      (target_width : Contract.width),
      Contract.law_join_keeps
        (nway_functions A join_choices join_depth fuel target_width)
        (nway_meaning A join_choices join_depth fuel target_width)).
Print Assumptions nway_join_keeps.
(* 24 *)
Check (nway_created_defined_at_uses
  : forall (A : Type) (join_choices : Join_env.choices)
      (join_depth : nat) (fuel : fuels)
      (target_width : Contract.width),
      Contract.law_created_defined_at_uses
        (nway_functions A join_choices join_depth fuel target_width)
        (nway_meaning A join_choices join_depth fuel target_width)).
Print Assumptions nway_created_defined_at_uses.
(* 25 *)
Check (nway_created_in_terms_at_uses
  : forall (A : Type) (join_choices : Join_env.choices)
      (join_depth : nat) (fuel : fuels)
      (target_width : Contract.width),
      Contract.law_created_in_terms_at_uses
        (nway_functions A join_choices join_depth fuel target_width)
        (nway_meaning A join_choices join_depth fuel target_width)).
Print Assumptions nway_created_in_terms_at_uses.
(* 26 *)
Check (nway_join_names
  : forall (A : Type) (join_choices : Join_env.choices)
      (join_depth : nat) (fuel : fuels)
      (target_width : Contract.width),
      Contract.law_join_names
        (nway_functions A join_choices join_depth fuel target_width)
        (nway_meaning A join_choices join_depth fuel target_width)).
Print Assumptions nway_join_names.
(* 27 *)
Check (nway_joinable
  : forall (A : Type) (join_choices : Join_env.choices)
      (join_depth : nat) (fuel : fuels)
      (target_width : Contract.width),
      Contract.law_joinable
        (nway_functions A join_choices join_depth fuel target_width)
        (nway_meaning A join_choices join_depth fuel target_width)).
Print Assumptions nway_joinable.
(* 28 *)
Check (nway_kept_defined_at_one_use
  : forall (A : Type) (join_choices : Join_env.choices)
      (join_depth : nat) (fuel : fuels)
      (target_width : Contract.width),
      Contract.law_kept_defined_at_one_use
        (nway_functions A join_choices join_depth fuel target_width)
        (nway_meaning A join_choices join_depth fuel target_width)).
Print Assumptions nway_kept_defined_at_one_use.
(* 29 *)
Check (nway_in_terms_stored
  : forall (A : Type) (join_choices : Join_env.choices)
      (join_depth : nat) (fuel : fuels)
      (target_width : Contract.width),
      Contract.law_in_terms_stored
        (nway_functions A join_choices join_depth fuel target_width)
        (nway_meaning A join_choices join_depth fuel target_width)).
Print Assumptions nway_in_terms_stored.
(* 30 *)
Check (nway_unknown_returns
  : forall (A : Type) (join_choices : Join_env.choices)
      (join_depth : nat) (fuel : fuels)
      (target_width : Contract.width),
      Contract.law_unknown_returns
        (nway_functions A join_choices join_depth fuel target_width)).
Print Assumptions nway_unknown_returns.
(* 31 *)
Check (nway_unknown
  : forall (A : Type) (join_choices : Join_env.choices)
      (join_depth : nat) (fuel : fuels)
      (target_width : Contract.width),
      Contract.law_unknown
        (nway_functions A join_choices join_depth fuel target_width)
        (nway_meaning A join_choices join_depth fuel target_width)).
Print Assumptions nway_unknown.
(* 32 *)
Check (nway_one_use_reports_nothing
  : forall (A : Type) (join_choices : Join_env.choices)
      (join_depth : nat) (fuel : fuels)
      (target_width : Contract.width),
      Contract.law_one_use_reports_nothing
        (nway_functions A join_choices join_depth fuel target_width)).
Print Assumptions nway_one_use_reports_nothing.
(* 33 *)
Check (nway_meet_of_alias
  : forall (A : Type) (join_choices : Join_env.choices)
      (join_depth : nat) (fuel : fuels)
      (target_width : Contract.width),
      Contract.law_meet_of_alias
        (nway_functions A join_choices join_depth fuel target_width)
        (nway_meaning A join_choices join_depth fuel target_width)).
Print Assumptions nway_meet_of_alias.
(* 34 *)
Check (nway_meet_with_alias
  : forall (A : Type) (join_choices : Join_env.choices)
      (join_depth : nat) (fuel : fuels)
      (target_width : Contract.width),
      Contract.law_meet_with_alias
        (nway_functions A join_choices join_depth fuel target_width)
        (nway_meaning A join_choices join_depth fuel target_width)).
Print Assumptions nway_meet_with_alias.
(* 35 *)
Check (nway_equal_forces
  : forall (A : Type) (join_choices : Join_env.choices)
      (join_depth : nat) (fuel : fuels)
      (target_width : Contract.width),
      Contract.law_equal_forces
        (nway_functions A join_choices join_depth fuel target_width)
        (nway_meaning A join_choices join_depth fuel target_width)).
Print Assumptions nway_equal_forces.
(* 36 *)
(* law_alias_made: not proved here. *)
(* 37 *)
(* law_call_keeps_equal: not proved here. *)
(* 38 *)
(* law_join_one_use_variables: not proved here. *)
(* 39 *)
(* law_join_one_use_plain: not proved here. *)
(* 40 *)
Check (nway_untyped_alone
  : forall (A : Type) (join_choices : Join_env.choices)
      (join_depth : nat) (fuel : fuels)
      (target_width : Contract.width),
      Contract.law_untyped_alone
        (nway_functions A join_choices join_depth fuel target_width)
        (nway_meaning A join_choices join_depth fuel target_width)).
Print Assumptions nway_untyped_alone.
(* The first class, and the record under the five laws that are
   not proved here. *)
Print Assumptions nway_model_has_the_first_class_with_no_premise.
Print Assumptions nway_model_has_the_second_class_under_five.
Check nway_model_has_the_second_class_under_five.
