From OxCamlFlambda2Types Require Import TypesContractDraft30Spec
  TypesContractDraft30Model TypesContractDraft30Examples.
Print Assumptions Constants.slices.
Print Assumptions Constants.unrestricted.
Print Assumptions Constants.use_added.
Print Assumptions Constants.join_returns.
Print Assumptions Constants.test_answers_true.
Print Assumptions Constants.folds_report.
Print Assumptions Constants.fork_fits.
Print Assumptions Constants.base_fits.
Print Assumptions Constants.constant_type_fits.
Print Assumptions Constants.x_is_a_naked_immediate.
Print Assumptions Constants.use_fits.
Print Assumptions Constants.use_knows_x_only.
Print Assumptions Constants.fork_knows_x_only.
Print Assumptions Constants.use_knows_x.
Print Assumptions Constants.no_symbol.
Print Assumptions Constants.use_has_no_symbol.
Print Assumptions Constants.fork_has_no_symbol.
Print Assumptions Constants.fork_knows_x.
Print Assumptions Constants.use_is_joinable.
Print Assumptions Constants.in_us.
Print Assumptions Constants.inputs_fit.
Print Assumptions Constants.nothing_brought_in.
Print Assumptions Constants.statics_are_valid.
Print Assumptions Constants.fork_admits_valuation0.
Print Assumptions Constants.premises_of_unrestricted_join_hold.
Print Assumptions Constants.unrestricted_join_applies.
Print Assumptions Constants.reported_variable_holds_the_argument.
Print Assumptions two_blocks_join_reports.
Print Assumptions made_for_field_is_new.
Print Assumptions First_class.class_laws.
Print Assumptions First_class.environment_made.
Print Assumptions First_class.types_made.
Print Assumptions First_class.meet_returns.
Print Assumptions First_class.argument_keeps_its_value.
Print Assumptions First_class.met_types_are_of_one_kind.
Print Assumptions First_class.binder_type_holds_more.
Print Assumptions One_number.calls_return.
Print Assumptions One_number.answer_has_the_value.
Print Assumptions One_number.in_terms_after_the_let.
Print Assumptions One_number.no_answer_out_of_terms.
Print Assumptions One_number.witness_answers_the_constant.
Print Assumptions One_number.only_the_variable_is_known.
Print Assumptions One_use.laws.
Print Assumptions One_use.calls_return.
Print Assumptions One_use.the_argument_is_brought_in.
Print Assumptions One_use.nothing_is_reported.
Print Assumptions One_use.environments_are_plain.
Print Assumptions One_use.handler_admits_the_argument.
Print Assumptions One_use.handler_is_plain.
Print Assumptions One_use.calls_after_the_join_return.
Print Assumptions One_use.entered_as_the_handler.
Print Assumptions One_use_lacks.the_second_use_lacks_a_variable.
Print Assumptions Alias.class_laws.
Print Assumptions Alias.calls_return.
Print Assumptions Alias.not_bottom.
Print Assumptions Alias.the_premises.
Print Assumptions Alias.q_is_new.
Print Assumptions Alias.every_class_is_local.
Print Assumptions Alias.parameter_holds_its_argument.
Print Assumptions Alias.handler_has_no_new_variable.
Print Assumptions Two_parameters.calls_return.
Print Assumptions Two_parameters.parameters_in_domain.
Print Assumptions Let_of_simple.calls_return.
Print Assumptions Let_of_simple.witness_answers_the_simple.
Print Assumptions Let_of_simple.let_variable_is_not_answered.
Print Assumptions Untag.laws.
Print Assumptions Untag.untag_calls_return.
Print Assumptions Untag.arm_calls_return.
Print Assumptions Untag.tag_calls_return.
Print Assumptions Untag.constant_calls_return.
Print Assumptions Untag.names.
Print Assumptions Untag.first_environment.
Print Assumptions Untag.untag_keeps_the_number.
Print Assumptions Untag.arm_is_taken.
Print Assumptions Untag.tagged_again_is_the_argument.
Print Assumptions Untag.tagged_constant_is_seven.
Print Assumptions Untag.the_argument_stores_the_shape.
Check Constants.premises_of_unrestricted_join_hold.
Check Constants.unrestricted_join_applies.
Check two_blocks_join_reports.
Check made_for_field_is_new.
Check First_class.argument_keeps_its_value.
Check First_class.binder_type_holds_more.
Check One_number.answer_has_the_value.
Check One_number.in_terms_after_the_let.
Check One_use.calls_return.
Check One_use.the_argument_is_brought_in.
Check One_use.handler_admits_the_argument.
Check One_use.entered_as_the_handler.
Check Constants.reported_variable_holds_the_argument.
Check One_use.nothing_is_reported.
Check One_use_lacks.the_second_use_lacks_a_variable.
Check One_use.environments_are_plain.
Check One_use.handler_is_plain.
Check Two_parameters.parameters_in_domain.
Check Let_of_simple.let_variable_is_not_answered.
Check Let_of_simple.witness_answers_the_simple.
Check First_class.met_types_are_of_one_kind.
