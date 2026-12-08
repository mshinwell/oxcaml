(* The model's meet with the join [cut_and_add] inside it (CutAndAdd.v)
   keeps what an environment holds aliased and what it passes over.

   [cut_and_add_keeps_aliased]: every answer of the meet of expanded
   types with this join has [steady_aliased] (HoldsAliasedMeet.v), at
   every fuel and for any choices. [cut_and_add_keeps_passed]: every
   answer has [steady_passed] (PassedOverMeet.v), at every fuel, for
   choices that do not define a known variable again. They are
   [aliased_at_every_fuel] and [passed_at_every_fuel] of this join,
   which the laws of what is held equal and of what is passed over
   ask (TypesContractDraft17Model.v). Each is a case of
   MeetCutAndAdd.v. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList OxCamlOption.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaContainerTypesSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar FlambdaBindingTime
  FlambdaTypingEnv FlambdaTypingEnvInvariantSpec FlambdaMeetGrammar
  FlambdaExpandHead FlambdaMeetEnv FlambdaMeet FlambdaMeetSpec
  MeetSteadyInterface1 MeetEnvSteady HoldsAliased HoldsAliasedMeet
  PassedOver PassedOverMeet CutAndAdd MeetStepJoined MeetCutAndAdd.
Import ListNotations.

Theorem cut_and_add_keeps_aliased (choices : meet_choices) :
  aliased_at_every_fuel (cut_and_add choices) choices.
Proof.
  intros fuel.
  apply (cut_and_add_keeps steady_aliased steady_aliased_refl
           steady_aliased_trans steady_aliased_steady steady_aliased_assume
           steady_aliased_increment_scope meet_env_functions_steady_aliased).
  - intros mh Hmh env env' extension H.
    assert (Hin : meet_in steady_aliased mh) by exact Hmh.
    apply (add_env_extension_in steady_aliased may_be_aliased)
      with (mh := mh) in H;
      [ exact H | at_steady_aliased Hin .. ].
  - exact steady_aliased_add_definition.
Qed.

Theorem cut_and_add_keeps_passed (choices : meet_choices) :
  define_again choices = false ->
  passed_at_every_fuel (cut_and_add choices) choices.
Proof.
  intros Honce fuel.
  apply (cut_and_add_keeps_once steady_passed steady_passed_refl
           steady_passed_trans steady_passed_steady steady_passed_assume
           steady_passed_increment_scope meet_env_functions_steady_passed);
    [ | exact Honce ].
  intros mh Hmh env env' extension H.
  assert (Hin : meet_in steady_passed mh) by exact Hmh.
  apply (add_env_extension_in steady_passed may_be_aliased) with (mh := mh)
    in H;
    [ exact H | at_steady_passed Hin .. ].
Qed.
