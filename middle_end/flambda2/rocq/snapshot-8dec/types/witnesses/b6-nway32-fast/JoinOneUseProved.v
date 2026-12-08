(* THE JOIN OF ONE PLAIN USE, OF THE MODEL WITH THE N-WAY JOIN INSIDE
   THE MEET: the statement of JoinOneUseStatement.v is proved, and so
   are the three laws of the join of one use.

   - [nway_join_of_one_plain_use]: the statement
     [nway_join_of_one_plain_use_statement]. For a plain fork and one
     plain use, where the model's join at a join point answers with
     the n-way join inside the meet, the answer is plain, and the same
     join with the join that forgets inside the meet gives the same
     answer. It is [join_of_one_plain_use] (JoinOneUse.v) at the two
     meets of the model, which the domain compares for every list of
     names to avoid (DomainNames.v).
   - [nway_join_laws]: [law_join], [law_join_one_use_variables] and
     [law_join_one_use_plain] of draft 32, for the functions
     [nway_functions] and the meaning [nway_meaning] of
     NwayFirstClass.v. No premise.
   - [nway_model_has_the_second_class_under_two]: the record
     [second_class_slice], under the two laws of the aliases,
     [law_alias_made] and [law_call_keeps_equal], which are not
     proved.
   - [nway_model_has_the_guarded_second_class_under_two]: the guarded
     record of the second class of draft 32, under the same two. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList OxCamlOption.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaContainerTypesSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar FlambdaTypingEnv
  FlambdaJoinEnv FlambdaJoinSpec FlambdaMeetEnv FlambdaMeet FlambdaMeetSpec
  FlambdaMeetExamplesSpec FlambdaJoinMeet FlambdaJoinEnvSpec
  FlambdaJoinMeetSpec TypesContractDraft32Spec TypesContractDraft32Model
  Domain NwayFirstClass NwayFirstClassNoPremise NwaySecondClass
  JoinOneUseStatement JoinOneUse.
From OxCamlFlambda2Types Require DomainNames.
Import ListNotations.

Theorem nway_join_of_one_plain_use : nway_join_of_one_plain_use_statement.
Proof.
  intros A join_choices choices join_depth fuel avoid cut_after fork use te'
    id a Hfork Huse Hjoin.
  exact (join_of_one_plain_use
           (Meet.meet_expanded_head
              (model_join_scoped_envs join_choices join_depth fuel) choices
              (fuel_of_meet fuel))
           (Meet.meet_expanded_head forgetful_join choices
              (fuel_of_meet fuel))
           (join_parameters join_depth) (fuel_of_env fuel) join_choices
           (model_join_of_types join_depth fuel) avoid cut_after fork use te'
           id a
           (fun names =>
              DomainNames.meet_expanded_head_simulated names
                (model_join_scoped_envs join_choices join_depth fuel) choices
                (fuel_of_meet fuel)
                (DomainNames.model_join_keeps_two_scoped names join_choices
                   join_depth fuel))
           Hfork Huse Hjoin).
Qed.

Theorem nway_join_laws (A : Type) (join_choices : Join_env.choices)
    (join_depth : nat) (fuel : fuels) (target_width : Contract.width) :
  Contract.law_join
    (nway_functions A join_choices join_depth fuel target_width)
    (nway_meaning A join_choices join_depth fuel target_width)
  /\ Contract.law_join_one_use_variables
       (nway_functions A join_choices join_depth fuel target_width)
       (nway_meaning A join_choices join_depth fuel target_width)
  /\ Contract.law_join_one_use_plain
       (nway_functions A join_choices join_depth fuel target_width)
       (nway_meaning A join_choices join_depth fuel target_width).
Proof.
  exact (nway_join_laws_of_the_statement A join_choices join_depth fuel
           target_width nway_join_of_one_plain_use).
Qed.

Theorem nway_model_has_the_second_class_under_two (A : Type)
    (join_choices : Join_env.choices) (join_depth : nat) (fuel : fuels)
    (target_width : Contract.width) :
  Contract.law_alias_made
    (nway_functions A join_choices join_depth fuel target_width)
    (nway_meaning A join_choices join_depth fuel target_width) ->
  Contract.law_call_keeps_equal
    (nway_functions A join_choices join_depth fuel target_width)
    (nway_meaning A join_choices join_depth fuel target_width) ->
  Contract.second_class_slice
    (nway_functions A join_choices join_depth fuel target_width)
    (nway_meaning A join_choices join_depth fuel target_width).
Proof.
  exact (nway_model_has_the_second_class_under_the_statement A join_choices
           join_depth fuel target_width nway_join_of_one_plain_use).
Qed.

(* The guarded record of the second class, which is the contract of
   draft 32, under the same two laws: the converse lemma of the Spec
   applied. *)
Theorem nway_model_has_the_guarded_second_class_under_two (A : Type)
    (join_choices : Join_env.choices) (join_depth : nat) (fuel : fuels)
    (target_width : Contract.width) :
  Contract.law_alias_made
    (nway_functions A join_choices join_depth fuel target_width)
    (nway_meaning A join_choices join_depth fuel target_width) ->
  Contract.law_call_keeps_equal
    (nway_functions A join_choices join_depth fuel target_width)
    (nway_meaning A join_choices join_depth fuel target_width) ->
  Contract.guarded_second_class_slice
    (nway_functions A join_choices join_depth fuel target_width)
    (nway_meaning A join_choices join_depth fuel target_width).
Proof.
  intros Halias_made Hkeeps_equal.
  exact (Contract.guarded_of_second_class_slice _ _
           (nway_model_has_the_second_class_under_two A join_choices
              join_depth fuel target_width Halias_made Hkeeps_equal)).
Qed.
