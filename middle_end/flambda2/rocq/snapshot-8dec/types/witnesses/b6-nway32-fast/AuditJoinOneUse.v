From Stdlib Require Import ZArith List Bool.
From OxCamlFlambda2Types Require Import FlambdaJoinEnv FlambdaJoinMeet
  TypesContractDraft32Spec TypesContractDraft32Model NwayFirstClass
  NwayFirstClassNoPremise NwaySecondClass NwayRangeLaws JoinOneUseStatement.
From OxCamlFlambda2Types Require DomainNames.

(* The statement, which is not proved. *)
Print nway_join_of_one_plain_use_statement.

(* What follows from it. *)
Check nway_join_laws_of_the_statement.
Print Assumptions nway_join_laws_of_the_statement.
Check nway_model_has_the_second_class_under_the_statement.
Print Assumptions nway_model_has_the_second_class_under_the_statement.

(* The range, with no premise. *)
Check nway_model_has_the_range_laws.
Print Assumptions nway_model_has_the_range_laws.
Check nway_model_has_the_second_range_laws.
Print Assumptions nway_model_has_the_second_range_laws.
Check (nway_range_join_one_use
  : forall (A : Type) (join_choices : Join_env.choices)
      (join_depth : nat) (fuel : fuels)
      (target_width : Contract.width),
      Contract.law_range_join_one_use_no_domain
        (nway_functions A join_choices join_depth fuel target_width)
        (nway_meaning A join_choices join_depth fuel target_width)
        (nway_second_range_meaning A join_choices join_depth fuel
           target_width)).
Print Assumptions nway_range_join_one_use.

(* The domain, for any names to avoid. *)
Check DomainNames.meet_expanded_head_simulated.
Print Assumptions DomainNames.meet_expanded_head_simulated.
Check DomainNames.add_equations0_simulated.
Print Assumptions DomainNames.add_equations0_simulated.
Check DomainNames.model_join_keeps_two_scoped.
Print Assumptions DomainNames.model_join_keeps_two_scoped.
