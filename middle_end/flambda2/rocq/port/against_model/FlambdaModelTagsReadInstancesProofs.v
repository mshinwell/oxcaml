(******************************************************************************
 *                                  OxCaml                                    *
 * -------------------------------------------------------------------------- *
 *                               MIT License                                  *
 *                                                                            *
 * Copyright (c) 2026 Jane Street Group LLC                                   *
 * opensource-contacts@janestreet.com                                         *
 *                                                                            *
 * Permission is hereby granted, free of charge, to any person obtaining a    *
 * copy of this software and associated documentation files (the "Software"), *
 * to deal in the Software without restriction, including without limitation  *
 * the rights to use, copy, modify, merge, publish, distribute, sublicense,   *
 * and/or sell copies of the Software, and to permit persons to whom the      *
 * Software is furnished to do so, subject to the following conditions:       *
 *                                                                            *
 * The above copyright notice and this permission notice shall be included    *
 * in all copies or substantial portions of the Software.                     *
 *                                                                            *
 * THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR *
 * IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,   *
 * FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL    *
 * THE AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER *
 * LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING    *
 * FROM, OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER        *
 * DEALINGS IN THE SOFTWARE.                                                  *
 ******************************************************************************)


(* Proofs of the statements of FlambdaModelTagsReadInstancesSpec.v, by
   computation. Nothing here needs review but that each theorem has
   the statement of its name. Nothing is assumed. *)

From Stdlib Require Import ZArith List Bool PeanoNat.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList OxCamlOption.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaContainerTypesSpec
  FlambdaContainerTypesProofs FlambdaValueSpec FlambdaSemanticsSpec
  FlambdaPrimitiveSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaTypeMeaningProofs FlambdaBindingTime
  FlambdaEnvAliases FlambdaEnvAliasesSpec FlambdaEnvAliasesProofs
  FlambdaEnvAliasesFollowProofs FlambdaTypingEnv FlambdaTypingEnvSpec
  FlambdaTypingEnvInvariantSpec FlambdaTypingEnvKindedSpec FlambdaJoinEnv
  FlambdaJoinSpec FlambdaJoinEnvSpec FlambdaJoinTypesExamplesSpec
  FlambdaMeetGrammar FlambdaMeetEnv FlambdaMeet FlambdaMeetSpec
  FlambdaMeetRelationFuelProofs FlambdaJoinMeet FlambdaJoinMeetExamplesSpec
  FlambdaJoinRepairProofs FlambdaSimplifyPruningSpec
  FlambdaSimplifyPruningProofs.
From SimplifyAgainstModel Require Import FlambdaModelTagsSpec
  FlambdaModelTagsJoinInstanceSpec FlambdaModelTagsJoinInstanceProofs
  FlambdaModelTagsReadSpec FlambdaModelTagsReadTestSpec
  FlambdaModelTagsReadTestProofs FlambdaModelTagsReadInstancesSpec.
Import ListNotations.

Local Open Scope Z_scope.

(* ======================================================================== *)
(* An environment that is given whole                                       *)
(* ======================================================================== *)

(* Where no two [Simple]s are known to be equal, the [Simple]s that
   are known to be equal are of one kind. *)
Lemma empty_aliases_kinded (tenv : Typing_env.t) :
  Typing_env.aliases tenv = Aliases.empty -> aliases_kinded tenv.
Proof.
  intros Hempty e e' kind kind' Haliased Hkind Hkind'.
  unfold aliased in Haliased.
  rewrite Hempty, !canonical_element_of_empty in Haliased. subst e'.
  destruct e as [x | sym | c]; cbn [simple_of_kind] in Hkind, Hkind'.
  - destruct Hkind as [ty Hty], Hkind' as [ty' Hty'].
    rewrite <- (find_kind _ _ _ _ Hty), <- (find_kind _ _ _ _ Hty').
    rewrite (find_same _ _ _ _ _ _ Hty Hty'). reflexivity.
  - destruct Hkind as [ty Hty], Hkind' as [ty' Hty'].
    rewrite <- (find_kind _ _ _ _ Hty), <- (find_kind _ _ _ _ Hty').
    rewrite (find_same _ _ _ _ _ _ Hty Hty'). reflexivity.
  - rewrite <- Hkind. exact Hkind'.
Qed.

(* A meet may be made in an environment that passes the tests, whose
   levels agree with its types, and in which no two [Simple]s are
   known to be equal. *)
Lemma tested_env_fits (tenv : Typing_env.t) :
  typing_env_well_formed tenv = true ->
  levels_agree tenv ->
  Typing_env.aliases tenv = Aliases.empty ->
  types_fit_b tenv = true ->
  typing_env_fits tenv.
Proof.
  intros Hwell_formed Hlevels Haliases Hfit.
  apply types_fit_b_fits;
    [ split; assumption | exact (empty_aliases_kinded tenv Haliases)
    | exact Hfit ].
Qed.

Lemma lookup_some_key {A : Type} (n : name) (a : A)
    (bindings : Keyed.finite_map name A) :
  Keyed.lookup name_eqb n bindings = Some a -> n ∈ map fst bindings.
Proof.
  intros Hlookup.
  apply (keyed_lookup_in name_eqb name_eqb_decides_equality) in Hlookup.
  exact (in_map fst _ _ Hlookup).
Qed.

(* The levels of an environment that is given whole agree with its
   types: each name that a level has an equation on is taken in
   turn. *)
Ltac levels_agree_by_cases :=
  let n := fresh "n" in
  let ty := fresh "ty" in
  let Hlookup := fresh "Hlookup" in
  let Hkey := fresh "Hkey" in
  intros n ty Hlookup;
  pose proof (lookup_some_key n ty _ Hlookup) as Hkey;
  vm_compute in Hkey;
  repeat
    (destruct Hkey as [<- | Hkey];
     [ vm_compute in Hlookup; injection Hlookup as <-; eexists; lazy;
       reflexivity
     | ]);
  destruct Hkey.

Lemma satisfied_by_entries (statics : static_env) (valuation : env)
    (tenv : Typing_env.t) :
  Typing_env.is_bottom tenv = false ->
  entries_satisfied_b statics tenv valuation = true ->
  Typing_env.aliases tenv = Aliases.empty ->
  typing_env_satisfied_strictly statics valuation tenv.
Proof.
  intros Hbottom Hentries Haliases.
  apply entries_give_strict_satisfaction;
    [ exact Hbottom | exact Hentries | ].
  rewrite Haliases. apply empty_respected.
Qed.

(* ======================================================================== *)
(* The first instance                                                       *)
(* ======================================================================== *)

Lemma source_fits : typing_env_fits example_source_env.
Proof.
  apply tested_env_fits;
    [ vm_compute; reflexivity | levels_agree_by_cases
    | vm_compute; reflexivity | vm_compute; reflexivity ].
Qed.

(* What the model's join answers, as the statement writes the call. *)
Lemma join_answer :
  model_join Join_env.compiler_choices compiler_choices 5 example_fuel
    [example_y; example_z; example_p; example_a] tags_instance_inputs
  = Some (the_target, the_analysis).
Proof. vm_compute. reflexivity. Qed.

Theorem tags_read_join_witness : tags_read_join_witness_statement.
Proof.
  intros statics. exists the_use, the_target, the_analysis.
  unfold tags_instance_valuation_of_target.
  split; [ exact source_fits | ].
  split; [ exact join_answer | ].
  split; [ exact use_at_first | ].
  split; [ exact (use_satisfied statics) | ].
  split; [ exact (source_satisfied statics) | ].
  split; [ apply tags_read_b_iff; vm_compute; reflexivity | ].
  split; [ apply tags_read_b_iff; vm_compute; reflexivity | ].
  split; [ exact (target_satisfied statics) | ].
  split; [ apply agrees_with_two_more; vm_compute; reflexivity | ].
  split; [ apply agrees_with_two_more; vm_compute; reflexivity | ].
  split; [ apply definitions_b_sound; vm_compute; reflexivity | ].
  split; [ apply definitions_b_sound; vm_compute; reflexivity | ].
  split.
  - apply no_tags_at_target. apply agrees_with_two_more; vm_compute;
      reflexivity.
  - apply tags_read_b_iff. vm_compute. reflexivity.
Qed.

(* ======================================================================== *)
(* The second instance                                                      *)
(* ======================================================================== *)

Definition lost_use : Typing_env.t :=
  Eval vm_compute in nth 0 lost_uses Typing_env.create.

Definition lost_target : Typing_env.t :=
  Eval vm_compute in
    match lost_joined with
    | Some (target, _) => target
    | None => Typing_env.create
    end.

Definition lost_analysis : Analysis.t unit :=
  Eval vm_compute in
    match lost_joined with
    | Some (_, analysis) => analysis
    | None => Analysis.empty
    end.

Lemma lost_joined_answer : lost_joined = Some (lost_target, lost_analysis).
Proof. vm_compute. reflexivity. Qed.

Lemma lost_use_at_first : use_at lost_inputs 0%nat lost_use.
Proof. exists tt. vm_compute. reflexivity. Qed.

Theorem tags_read_at_lost_instance : tags_read_at_lost_instance_statement.
Proof.
  intros statics. exists lost_use, lost_target, lost_analysis.
  split; [ exact lost_use_at_first | ].
  split; [ exact lost_joined_answer | ].
  split.
  { intros Hread. apply tags_read_b_iff in Hread. vm_compute in Hread.
    discriminate Hread. }
  split; [ apply satisfied_by_entries; vm_compute; reflexivity | ].
  split; [ apply satisfied_by_entries; vm_compute; reflexivity | ].
  split; [ apply tags_read_b_iff; vm_compute; reflexivity | ].
  split; [ apply tags_read_b_iff; vm_compute; reflexivity | ].
  split; [ apply satisfied_by_entries; vm_compute; reflexivity | ].
  apply tags_read_b_iff. vm_compute. reflexivity.
Qed.

(* ======================================================================== *)
(* The third instance                                                       *)
(* ======================================================================== *)

Definition the_before : Typing_env.t := Eval vm_compute in meet_env_before.

Definition the_after : Typing_env.t :=
  Eval vm_compute in
    match meet_env_after with
    | Some tenv => tenv
    | None => Typing_env.create
    end.

Lemma before_is : meet_env_before = the_before.
Proof. vm_compute. reflexivity. Qed.

(* What the model's meet answers, as the statement writes the call. *)
Lemma after_is :
  model_add_equation Join_env.compiler_choices compiler_choices 5
    example_fuel meet_env_before (Name_var meet_q) meet_added_type
  = Some the_after.
Proof. vm_compute. reflexivity. Qed.

Lemma before_fits : typing_env_fits the_before.
Proof.
  apply tested_env_fits;
    [ vm_compute; reflexivity | levels_agree_by_cases
    | vm_compute; reflexivity | vm_compute; reflexivity ].
Qed.

Theorem tags_read_meet_witness : tags_read_meet_witness_statement.
Proof.
  intros statics. exists the_after.
  split; [ rewrite before_is; exact before_fits | ].
  split; [ exact after_is | ].
  split; [ apply satisfied_by_entries; vm_compute; reflexivity | ].
  split; [ apply tags_read_b_iff; vm_compute; reflexivity | ].
  split.
  - intros v Hvalue. vm_compute in Hvalue. injection Hvalue as <-.
    apply type_tags_read_b_iff. vm_compute. reflexivity.
  - apply tags_read_b_iff. vm_compute. reflexivity.
Qed.
