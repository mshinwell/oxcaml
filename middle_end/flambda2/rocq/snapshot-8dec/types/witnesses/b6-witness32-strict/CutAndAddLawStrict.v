(* The meet that joins nothing has the contracts of the meet, for the
   choices of the model in which a [Get_tag] relation holds only of a
   block.

   This file is for that model, with the premise more in the contract
   of the join that CutAndAddLaw.v describes.

   [meet_has_contracts]: the meet of expanded types that is given the
   join of CutAndAdd.v has its two contracts at every fuel, for
   choices that give a [Get_tag] scrutinee one of the two types
   ([get_tag_choice_sound]), do not define a variable again, and lift
   the variables of a single case. [meet_has_contract]: so that meet
   has [meet_contract]; [typing_env_functions_sound_with]: and the
   functions that add to a typing environment have their contracts.

   [only_get_tag_of_blocks], which gives the scrutinee the compiler's
   type, is such a choice ([at_only_get_tag_of_blocks]). *)

From Stdlib Require Import ZArith List Bool Lia.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList OxCamlOption.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaContainerTypesSpec FlambdaSemanticsSpec FlambdaClosuresSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaTypingEnv FlambdaTypingEnvSpec
  FlambdaMeetGrammar FlambdaExpandHead FlambdaMeetEnv FlambdaMeet
  FlambdaMeetSpec FlambdaMeetEnvSpec FlambdaMeetEnvProofs
  FlambdaMeetValidity FlambdaMeetChoicesSpec FlambdaMeetClosuresSpec
  FlambdaMeetClosuresProofs FlambdaMeetFuelSpec FlambdaMeetFuelProofs
  CutAndAdd CutAndAddLaw.
Import ListNotations.

Section Law.

Variable choices : meet_choices.
Hypothesis get_tag : get_tag_choice_sound choices.
Hypothesis define_once : define_again choices = false.
Hypothesis lift : lift_variables_of_single_case choices = true.

Theorem meet_has_contracts (fuel : nat) :
  meet_expanded_head_keeps
    (Meet.meet_expanded_head (cut_and_add choices) choices fuel)
  /\ meet_expanded_head_sound
       (Meet.meet_expanded_head (cut_and_add choices) choices fuel).
Proof.
  exact (meet_expanded_head_fuel_ok (cut_and_add choices) choices get_tag
           (fun mh Hkeeps Hsound _ =>
              value_heads_of_join_at_for (V := standard_validity)
                (cut_and_add choices) choices mh
                (cut_and_add_sound choices define_once) define_once lift
                Hkeeps Hsound)
           fuel).
Qed.

Theorem meet_has_contract (fuel : nat) :
  meet_contract (Meet.meet (cut_and_add choices) choices fuel).
Proof.
  destruct (meet_has_contracts fuel) as [Hkeeps Hsound].
  exact (meet_of_fuel_contract (cut_and_add choices) choices fuel Hkeeps
           Hsound).
Qed.

Theorem typing_env_functions_sound_with (fuel : nat) :
  add_equation_sound
    (Flambda2_types.add_equation (cut_and_add choices) choices fuel)
  /\ add_env_extension_sound
       (Flambda2_types.add_env_extension (cut_and_add choices) choices fuel)
  /\ add_equations_on_params_sound_where_known
       (Flambda2_types.add_equations_on_params (cut_and_add choices) choices
          fuel).
Proof.
  destruct (meet_has_contracts fuel) as [Hkeeps Hsound].
  exact (typing_env_functions_sound (cut_and_add choices) choices fuel
           Hkeeps Hsound).
Qed.

End Law.

Theorem at_only_get_tag_of_blocks (fuel : nat) :
  meet_expanded_head_keeps
    (Meet.meet_expanded_head (cut_and_add only_get_tag_of_blocks)
       only_get_tag_of_blocks fuel)
  /\ meet_expanded_head_sound
       (Meet.meet_expanded_head (cut_and_add only_get_tag_of_blocks)
          only_get_tag_of_blocks fuel).
Proof.
  exact (meet_has_contracts only_get_tag_of_blocks (or_introl eq_refl)
           eq_refl eq_refl fuel).
Qed.
