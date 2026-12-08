(* The meet that joins nothing has the contracts of the meet.

   This file is for the model in which the contract of the join that
   the meet is given ([join_scoped_envs_sound], FlambdaMeetSpec.v) has
   one premise more: each environment joined is the environment of the
   meet one scope further ([one_scope_further]). The meet has that in
   hand at both places where it calls the join.

   [cut_and_add_sound]: the join of CutAndAdd.v has that contract, for
   choices that do not define a variable again.

   So, by the theorems of the model for a join that has its contract,
   with [repaired_choices] and at every fuel:
   [meet_with_cut_and_add_has_contracts], the meet of expanded types
   that is given this join has its two contracts;
   [meet_with_cut_and_add_contract], that meet has [meet_contract], of
   which [meet_sound] is the first part; and
   [typing_env_functions_with_cut_and_add], the functions that add to
   a typing environment have their contracts.

   The first is the statement that the model proves of the join that
   forgets ([meet_with_forgetful_join_has_contracts_statement],
   FlambdaJoinMeetSpec.v), with this join in its place. *)

From Stdlib Require Import ZArith List Bool Lia.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList OxCamlOption.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaContainerTypesSpec FlambdaSemanticsSpec FlambdaClosuresSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaTypingEnv FlambdaTypingEnvSpec
  FlambdaMeetGrammar FlambdaExpandHead FlambdaMeetEnv FlambdaMeet
  FlambdaMeetSpec FlambdaMeetEnvSpec FlambdaMeetEnvProofs
  FlambdaMeetClosuresSpec FlambdaMeetClosuresProofs FlambdaMeetFuelSpec
  CutAndAdd.
Import ListNotations.

Theorem cut_and_add_sound (choices : meet_choices) :
  define_again choices = false ->
  join_scoped_envs_sound (cut_and_add choices).
Proof.
  intros Hdefine mh initial_env result scoped_envs initial_tenv Hsound
    Hkeeps Hfits Hscoped Hagree Hfurther Hjoin.
  apply (cut_and_add_sound_where choices Hdefine mh initial_env result
           scoped_envs); try assumption.
  intros scoped_env ->. apply Hfurther. left. reflexivity.
Qed.

(* The join, with the choices of the meet that the model proves. *)
Definition repaired_cut_and_add : join_scoped_envs :=
  cut_and_add repaired_choices.

Lemma repaired_cut_and_add_sound :
  join_scoped_envs_sound repaired_cut_and_add.
Proof. exact (cut_and_add_sound repaired_choices eq_refl). Qed.

Theorem meet_with_cut_and_add_has_contracts (fuel : nat) :
  meet_expanded_head_keeps
    (Meet.meet_expanded_head repaired_cut_and_add repaired_choices fuel)
  /\ meet_expanded_head_sound
       (Meet.meet_expanded_head repaired_cut_and_add repaired_choices fuel).
Proof.
  exact (meet_to_prove_expanded_heads repaired_cut_and_add fuel
           repaired_cut_and_add_sound).
Qed.

Theorem meet_with_cut_and_add_contract (fuel : nat) :
  meet_contract (Meet.meet repaired_cut_and_add repaired_choices fuel).
Proof.
  exact (meet_to_prove_sound repaired_cut_and_add fuel
           repaired_cut_and_add_sound).
Qed.

Theorem typing_env_functions_with_cut_and_add (fuel : nat) :
  add_equation_sound
    (Flambda2_types.add_equation repaired_cut_and_add repaired_choices fuel)
  /\ add_env_extension_sound
       (Flambda2_types.add_env_extension repaired_cut_and_add
          repaired_choices fuel)
  /\ add_equations_on_params_sound_where_known
       (Flambda2_types.add_equations_on_params repaired_cut_and_add
          repaired_choices fuel).
Proof.
  exact (typing_env_functions_of_meet_to_prove repaired_cut_and_add fuel
           repaired_cut_and_add_sound).
Qed.
