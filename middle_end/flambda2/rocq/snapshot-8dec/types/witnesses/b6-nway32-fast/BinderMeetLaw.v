(* The first premise of the first class on the n-way meet is proved.

   This copy is B2S's file (overnight-8dec/stream-b/b2/binder-meet) for
   draft 32 of the contract of the types, beside the copy of
   NwayFirstClass.v: the model with the strict Get_tag. Only this
   paragraph is changed. It is not in the tree. It follows no file of
   the compiler.

   NwayFirstClass.v proves the laws of the first class of the model
   with the n-way join inside the meet under three premises. The
   first, [binder_meet_agrees], says: where one type is of a binder
   that states nothing, the n-way meet answers what the meet of the
   witness beside (the join that forgets) answers. Here:
   - [nway_binder_meet_agrees]: the premise holds. It is
     [model_meet_with_weak_agrees] of BinderMeet.v: nothing is asked of
     the environment or of the other type;
   - [nway_meet_with_no_premise], [nway_meet_bottom_with_no_premise],
     [nway_meet_binder_states_nothing_with_no_premise]: the three laws
     that rested on it;
   - [nway_model_has_the_first_class_under_two]: the laws of the first
     class under the two premises that are left,
     [untyped_equation_agrees] and [law_call_keeps_passed_over]. *)

From Stdlib Require Import ZArith List Bool Lia.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList OxCamlOption.
From OxCamlFlambda2 Require Import FlambdaTermLanguage
  FlambdaContainerTypesSpec FlambdaContainerTypesProofs
  FlambdaSemanticsSpec FlambdaClosuresSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeGrammarProofs FlambdaTypeMeaningSpec FlambdaTypeMeaningProofs
  FlambdaTypeWellFormedSpec
  FlambdaTypeWellFormedProofs FlambdaTypeAliasKindsSpec
  FlambdaTypeAliasKindsProofs FlambdaTypeCreatorsSpec
  FlambdaTypeCreatorsProofs FlambdaBindingTime FlambdaEnvAliases
  FlambdaEnvAliasesSpec FlambdaEnvAliasesProofs FlambdaTypingEnv
  FlambdaTypingEnvSpec FlambdaTypingEnvProofs FlambdaTypingEnvInvariantSpec
  FlambdaTypingEnvInvariantProofs FlambdaTypingEnvKindedSpec
  FlambdaTypingEnvKindedProofs FlambdaTypingEnvOperationsSpec
  FlambdaTypingEnvOperationsProofs FlambdaTypingEnvRefinementSpec
  FlambdaTypingEnvRefinementProofs FlambdaMeetGrammar FlambdaExpandHead
  FlambdaMeetEnv FlambdaMeet FlambdaMeetSpec FlambdaMeetStepsSpec
  FlambdaMeetStepsProofs FlambdaMeetEnvSpec FlambdaMeetEnvProofs
  FlambdaMeetImmediateProofs FlambdaMeetFuelSpec FlambdaMeetFuelProofs
  FlambdaTypingEnvFitsSpec FlambdaTypingEnvFitsProofs
  FlambdaTypingEnvKeptSpec FlambdaTypingEnvKeptProofs FlambdaProvers
  FlambdaProversSpec FlambdaProversProofs FlambdaMeetKeepsSpec
  FlambdaMeetKeepsProofs FlambdaMeetExamplesSpec FlambdaJoinEnv
  FlambdaJoinSpec FlambdaJoinEnvSpec FlambdaJoinEnvProofs
  FlambdaJoinStateSpec FlambdaJoinDefineSpec FlambdaJoinDefineProofs
  FlambdaJoinFitsSpec FlambdaJoinKindsSpec FlambdaJoinMeet
  FlambdaJoinMeetSpec FlambdaJoinMeetProofs FlambdaJoinMeetFitsSpec
  FlambdaJoinMeetFitsProofs FlambdaJoinProofs FlambdaJoinInTermsSpec
  FlambdaJoinInTermsProofs FlambdaJoinStateProofs FlambdaJoinFitsProofs
  FlambdaJoinAddsSpec FlambdaJoinAddsProofs FlambdaJoinKindsProofs
  FlambdaJoinNamesSpec FlambdaJoinNamesProofs FlambdaJoinTypes
  FlambdaJoinTypesSpec FlambdaJoinWellFormedSpec FlambdaJoinWellFormedProofs
  FlambdaJoinEquationNamesSpec FlambdaJoinEquationNamesProofs
  FlambdaJoinRepairSpec FlambdaJoinRepairProofs FlambdaJoinBroughtInSpec
  FlambdaJoinBroughtInProofs FlambdaCodeAgeRelation
  FlambdaTypingEnvCodeAgeSpec FlambdaTypingEnvCodeAgeProofs
  FlambdaMeetScopesProofs FlambdaMeetSatisfiedLaws FlambdaMeetChoicesSpec
  FlambdaMeetChoicesProofs TypesContractDraft32Spec
  TypesContractDraft32Model.
From OxCamlFlambda2Types Require ChecksPassOneUse MeetSteadyInterface1
  MeetEnvSteady MeetStepSteady ChecksPassAccounted HoldsAliased
  HoldsAliasedMeet HoldsAliasedJoin PassedOver MeetStepOnce PassedOverMeet
  PassedOverJoin.
From OxCamlFlambda2Types Require Import
  Domain DomainSim DomainTheorem.

From OxCamlFlambda2Types Require Import NwayFirstClass BinderMeet.
Import ListNotations.

Section Nway.

(* The parameters of the n-way model, as in NwayFirstClass.v. *)
Variable A : Type.
Variable join_choices : Join_env.choices.
Variable join_depth : nat.
Variable fuel : fuels.
Variable target_width : Contract.width.

(* Where one type is of a binder that states nothing, the n-way meet
   answers what the meet of the witness beside answers. *)
Theorem nway_binder_meet_agrees
    : binder_meet_agrees A join_choices join_depth fuel target_width.
Proof.
  intros te t1 t2 answer _ Hof Hanswer.
  destruct (meet_call (nway_join join_choices join_depth fuel)
              only_get_tag_of_blocks (fuel_of_meet fuel) A join_choices
              join_depth fuel target_width te t1 t2 answer Hanswer)
    as (r & Hmeet & <-).
  assert (Hweak : weak_type t1 \/ weak_type t2).
  { destruct Hof as [(w & k & ps & _ & Ht) | (w & k & ps & _ & Ht)];
      cbn in Ht; injection Ht as <-; [ left | right ];
      apply unknown_with_subkind_weak. }
  pose proof (model_meet_with_weak_agrees join_choices only_get_tag_of_blocks
                join_depth fuel te t1 t2 r Hweak Hmeet) as Hbeside.
  cbn. rewrite Hbeside. reflexivity.
Qed.

(* The three laws that rested on the premise. *)
Theorem nway_meet_with_no_premise
    : Contract.law_meet
        (nway_functions A join_choices join_depth fuel target_width)
        (nway_meaning A join_choices join_depth fuel target_width).
Proof.
  exact (nway_meet A join_choices join_depth fuel target_width
           nway_binder_meet_agrees).
Qed.

Theorem nway_meet_bottom_with_no_premise
    : Contract.law_meet_bottom
        (nway_functions A join_choices join_depth fuel target_width)
        (nway_meaning A join_choices join_depth fuel target_width).
Proof.
  exact (nway_meet_bottom A join_choices join_depth fuel target_width
           nway_binder_meet_agrees).
Qed.

Theorem nway_meet_binder_states_nothing_with_no_premise
    : Contract.law_meet_binder_states_nothing
        (nway_functions A join_choices join_depth fuel target_width)
        (nway_meaning A join_choices join_depth fuel target_width).
Proof.
  exact (nway_meet_binder_states_nothing A join_choices join_depth fuel
           target_width nway_binder_meet_agrees).
Qed.

(* The laws of the first class, of the n-way model, under the two
   premises that are left. *)
Theorem nway_model_has_the_first_class_under_two :
  untyped_equation_agrees A join_choices join_depth fuel target_width ->
  Contract.law_call_keeps_passed_over
    (nway_functions A join_choices join_depth fuel target_width)
    (nway_meaning A join_choices join_depth fuel target_width) ->
  Contract.first_class_slice
    (nway_functions A join_choices join_depth fuel target_width)
    (nway_meaning A join_choices join_depth fuel target_width).
Proof.
  exact (nway_model_has_the_first_class A join_choices join_depth fuel
           target_width nway_binder_meet_agrees).
Qed.

End Nway.
