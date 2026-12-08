(* THE TWO RECORDS OF THE RANGE, OF THE MODEL WITH THE N-WAY JOIN
   INSIDE THE MEET (draft 32, the choices [only_get_tag_of_blocks]),
   with no premise: [nway_model_has_the_range_laws] and
   [nway_model_has_the_second_range_laws]. The second has the law of
   the range for the join of one use ([nway_range_join_one_use]).

   The Model file proves the two records for every join inside the
   meet, the second where the join of two environments to which
   nothing was added answers the typing environment that it was given
   ([joins_two_of_nothing], NumbersInRange.v). The n-way join does:
   [nway_join_of_two_scoped] (B2S's DomainJoin.v).

   The functions are [nway_functions] and the meaning is
   [nway_meaning] (NwayFirstClass.v); the predicates of the range are
   those of the Model file. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList OxCamlOption.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaContainerTypesSpec FlambdaSemanticsSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar FlambdaBindingTime
  FlambdaTypingEnv FlambdaJoinEnv FlambdaJoinSpec FlambdaMeetGrammar
  FlambdaMeetEnv FlambdaMeet FlambdaMeetSpec FlambdaMeetChoicesSpec
  FlambdaJoinMeet FlambdaJoinMeetSpec TypesContractDraft32Spec
  TypesContractDraft32Model DomainJoin NwayFirstClass.
From OxCamlFlambda2Types Require NumbersInRange.
Import ListNotations.

Section Nway.

Variable A : Type.
Variable join_choices : Join_env.choices.
Variable join_depth : nat.
Variable fuel : fuels.
Variable target_width : Contract.width.

Local Abbreviation F :=
  (nway_functions A join_choices join_depth fuel target_width).
Local Abbreviation M :=
  (nway_meaning A join_choices join_depth fuel target_width).

(* The n-way join of two environments to which nothing was added
   answers the typing environment that it was given. *)
Lemma nway_joins_two_of_nothing :
  NumbersInRange.joins_two_of_nothing
    (nway_join join_choices join_depth fuel).
Proof.
  intros mh env result Hjoin.
  exact (proj1 (nway_join_of_two_scoped _ _ _ _ _ _ _ Hjoin)).
Qed.

(* The predicates of the two records of the range, as the Model file
   has them. *)
Definition nway_range_meaning : Contract.range_meaning F :=
  model_range_meaning (nway_join join_choices join_depth fuel)
    only_get_tag_of_blocks (fuel_of_meet fuel) A join_choices join_depth fuel
    target_width.

Definition nway_second_range_meaning : Contract.range_meaning F :=
  model_range_meaning_with (nway_join join_choices join_depth fuel)
    only_get_tag_of_blocks (fuel_of_meet fuel) A join_choices join_depth fuel
    target_width true.

(* The Model file proves the two records with its own meaning. One
   law of them reads what is plain and what is mild: the law of an
   equation, which is stated in the domain of the equation. With the
   Model's meaning every environment is plain and every type is mild,
   so the Model's law is for every equation. The other laws are the
   same statements with the meaning [nway_meaning]. *)
Lemma range_laws_of_the_model (R : Contract.range_meaning F) :
  Contract.range_laws F
    (model_meaning (nway_join join_choices join_depth fuel)
       only_get_tag_of_blocks (fuel_of_meet fuel) A join_choices join_depth
       fuel target_width)
    R ->
  Contract.range_laws F M R.
Proof.
  intros Hmodel.
  pose proof (Contract.range_add_equation _ _ _ Hmodel) as Hequation.
  destruct Hmodel.
  constructor; try assumption.
  intros te te' n t Hfits _ Htype Henv Hty Hadd.
  exact (Hequation te te' n t Hfits (or_intror (conj I I)) Htype Henv Hty
           Hadd).
Qed.

Theorem nway_model_has_the_range_laws
    : Contract.range_laws F M nway_range_meaning.
Proof.
  exact (range_laws_of_the_model _
           (model_range_laws (nway_join join_choices join_depth fuel)
              only_get_tag_of_blocks (fuel_of_meet fuel) A join_choices
              join_depth fuel target_width)).
Qed.

Theorem nway_model_has_the_second_range_laws
    : Contract.second_range_laws F M nway_second_range_meaning.
Proof.
  destruct (model_second_range_laws (nway_join join_choices join_depth fuel)
              only_get_tag_of_blocks (fuel_of_meet fuel) A join_choices
              join_depth fuel target_width nway_joins_two_of_nothing)
    as [Hfirst].
  constructor; [ exact (range_laws_of_the_model _ Hfirst) | assumption .. ].
Qed.

(* The law of the range for the join of one use, by its name. *)
Theorem nway_range_join_one_use
    : Contract.law_range_join_one_use_no_domain F M nway_second_range_meaning.
Proof.
  exact (Contract.range_join_one_use _ _ _
           nway_model_has_the_second_range_laws).
Qed.

End Nway.
