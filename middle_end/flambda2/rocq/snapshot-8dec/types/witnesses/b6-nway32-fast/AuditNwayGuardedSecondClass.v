From Stdlib Require Import ZArith List Bool.
From OxCamlFlambda2Types Require Import FlambdaJoinEnv FlambdaJoinMeet
  TypesContractDraft32Spec TypesContractDraft32Model NwayFirstClass
  AliasesCarriedNWay NwayGuardedSecondClass.

(* B2S's record of the second class, with no premise. *)
Check (nway_model_has_the_second_class
  : forall (A : Type) (join_choices : Join_env.choices)
      (join_depth : nat) (fuel : fuels)
      (target_width : Contract.width),
      Contract.second_class_slice
        (nway_functions A join_choices join_depth fuel target_width)
        (nway_meaning A join_choices join_depth fuel target_width)).
Print Assumptions nway_model_has_the_second_class.

(* The guarded record of the second class, with no premise. *)
Check (nway_model_has_the_guarded_second_class
  : forall (A : Type) (join_choices : Join_env.choices)
      (join_depth : nat) (fuel : fuels)
      (target_width : Contract.width),
      Contract.guarded_second_class_slice
        (nway_functions A join_choices join_depth fuel target_width)
        (nway_meaning A join_choices join_depth fuel target_width)).
Print Assumptions nway_model_has_the_guarded_second_class.
