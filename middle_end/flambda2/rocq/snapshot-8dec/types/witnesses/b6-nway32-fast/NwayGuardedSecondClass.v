(* THE MODEL WITH THE N-WAY JOIN INSIDE THE MEET HAS THE GUARDED RECORD
   OF THE SECOND CLASS OF DRAFT 32, WITH NO PREMISE, at the choices
   [only_get_tag_of_blocks].

   [nway_model_has_the_guarded_second_class]: the record
   [guarded_second_class_slice] of TypesContractDraft32Spec.v, of the
   functions [nway_functions] and the meaning [nway_meaning] of
   NwayFirstClass.v. It is the converse lemma of the Spec applied to
   B2S's [nway_model_has_the_second_class] (AliasesCarriedNWay.v), which
   has the record of the second class with no premise: B2S proved the
   two laws of the aliases, [law_alias_made] and
   [law_call_keeps_equal], which JoinOneUseProved.v has as premises. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlFlambda2Types Require Import FlambdaJoinEnv FlambdaJoinMeet
  TypesContractDraft32Spec TypesContractDraft32Model NwayFirstClass
  AliasesCarriedNWay.

Theorem nway_model_has_the_guarded_second_class (A : Type)
    (join_choices : Join_env.choices) (join_depth : nat) (fuel : fuels)
    (target_width : Contract.width) :
  Contract.guarded_second_class_slice
    (nway_functions A join_choices join_depth fuel target_width)
    (nway_meaning A join_choices join_depth fuel target_width).
Proof.
  exact (Contract.guarded_of_second_class_slice _ _
           (nway_model_has_the_second_class A join_choices join_depth fuel
              target_width)).
Qed.
