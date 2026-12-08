From Stdlib Require Import ZArith List Bool.
From OxCamlFlambda2Types Require Import FlambdaJoinEnv FlambdaJoinMeet
  TypesContractDraft32Spec TypesContractDraft32Model NwayFirstClass
  NwayFirstClassNoPremise NwaySecondClass JoinOneUseStatement JoinOneUse
  JoinOneUseProved.

(* The walk, for any two meets that the domain compares. *)
Check @join_of_one_plain_use.
Print Assumptions join_of_one_plain_use.
Check project_nothing_flat.
Print Assumptions project_nothing_flat.

(* The statement, proved. *)
Check (nway_join_of_one_plain_use : nway_join_of_one_plain_use_statement).
Print Assumptions nway_join_of_one_plain_use.

(* The three laws, with no premise. *)
Check nway_join_laws.
Print Assumptions nway_join_laws.

(* The record of the second class, under the two laws of the aliases. *)
Check nway_model_has_the_second_class_under_two.
Print Assumptions nway_model_has_the_second_class_under_two.

(* The guarded record of the second class, under the same two. *)
Check nway_model_has_the_guarded_second_class_under_two.
Print Assumptions nway_model_has_the_guarded_second_class_under_two.
