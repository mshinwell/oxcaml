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


(* The proof of the statement of FlambdaModelFitsWitnessSpec.v. Nothing
   here needs review but that the theorem has the statement of its
   name. This file names the model only, and it moves to the model
   with its Spec file. Nothing is assumed.

   Where the proof comes from. The structure of the proof of
   [typing_env_fits] (a test of the types of the environment, decided
   by computation; the invariant, with [levels_agree] by going through
   the equations; [aliases_kinded] by the model's statements for the
   functions that build the environment) is that of the model's
   FlambdaMeetParamsProofs.example_params_env_fits, which is of an
   environment without an alias. The first lemma is not the same. That
   proof applies FlambdaSimplifySwitchProofs.plain_types_fits, whose
   test admits no alias inside a type. This one applies
   FlambdaSimplifyPruningProofs.types_fit_b_fits, whose test
   [types_fit_b] admits the aliases that are of the kinds of their
   types. What is added is the step of [add_alias_of_new_variable]
   ([alias_step_kinded]), by the model's
   FlambdaTypingEnvKindedProofs.add_alias_aliases_kinded and
   replace_equation_aliases_kinded. The environments between the
   steps are named ([env_p0] to [env_y]) so that each premise of a
   step is a closed fact, which [vm_compute] decides. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList OxCamlOption.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaContainerTypesSpec
  FlambdaContainerTypesProofs FlambdaSemanticsSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeGrammarProofs FlambdaBindingTime FlambdaEnvAliases
  FlambdaEnvAliasesSpec FlambdaEnvAliasesInvariantSpec
  FlambdaEnvAliasesInvariantProofs FlambdaTypingEnv FlambdaTypingEnvSpec
  FlambdaTypingEnvInvariantSpec FlambdaTypingEnvKindedSpec
  FlambdaTypingEnvKindedProofs FlambdaTypingEnvExamplesSpec
  FlambdaTypingEnvExamplesProofs FlambdaMeetSpec FlambdaSimplifyPruningSpec
  FlambdaSimplifyPruningProofs.
From SimplifyAgainstModel Require Import FlambdaModelFitsWitnessSpec.
Import ListNotations.

Local Open Scope Z_scope.

(* ======================================================================== *)
(* The environments between the steps                                       *)
(* ======================================================================== *)

Definition or_create (o : option Typing_env.t) : Typing_env.t :=
  match o with
  | Some tenv => tenv
  | None => Typing_env.create
  end.

Definition env_p0 : Typing_env.t :=
  Typing_env.add_variable_definition Typing_env.create example_p Value
    Name_mode.normal.

Definition env_p : Typing_env.t :=
  Typing_env.replace_equation env_p0 (Name_var example_p)
    (these_tagged_immediates [7; 8]).

Definition env_x0 : Typing_env.t :=
  Typing_env.add_variable_definition env_p example_x Value Name_mode.normal.

Definition env_x : Typing_env.t :=
  or_create
    (add_alias_of_new_variable env_x0 example_x Value (Var example_p)).

Definition env_c0 : Typing_env.t :=
  Typing_env.add_variable_definition env_x example_c Value Name_mode.normal.

Definition env_c : Typing_env.t :=
  Typing_env.replace_equation env_c0 (Name_var example_c)
    example_closure_type.

Definition env_y0 : Typing_env.t :=
  Typing_env.add_variable_definition env_c example_y Value Name_mode.normal.

Definition env_y : Typing_env.t :=
  or_create
    (add_alias_of_new_variable env_y0 example_y Value (Var example_p)).

Lemma example_env_is_env_y : example_env = Some env_y.
Proof. vm_compute. reflexivity. Qed.

(* ======================================================================== *)
(* The aliases stay kinded                                                  *)
(* ======================================================================== *)

Lemma well_formed_aliases_consistent (tenv : Typing_env.t) :
  typing_env_well_formed tenv = true ->
  aliases_consistent (Typing_env.aliases tenv).
Proof.
  intros Hwf. apply aliases_consistent_b_iff.
  unfold typing_env_well_formed in Hwf.
  apply andb_prop in Hwf. destruct Hwf as [_ Haliases].
  do 3 (apply andb_prop in Haliases; destruct Haliases as [Haliases _]).
  exact Haliases.
Qed.

(* One step of [add_alias_of_new_variable], between a variable and a
   [Simple] of the kind of values that the environment has not
   demoted. The sixth premise is of the name that the step demotes: it
   is of the kind of values in the environment that [add_alias]
   answers. *)
Lemma alias_step_kinded (tenv : Typing_env.t) (x : variable) (s : simple) :
  typing_env_well_formed tenv = true ->
  is_canonical_b (Typing_env.aliases tenv) (Var x) = true ->
  is_canonical_b (Typing_env.aliases tenv) s = true ->
  simple_of_kind tenv (Var x) Value ->
  simple_of_kind tenv s Value ->
  (∀ result : Typing_env.add_alias_result,
     Typing_env.add_alias tenv (Var x) s = Some (Ok result) ->
     simple_of_kind (Typing_env.add_alias_result_t result)
       (simple_of_name (Typing_env.demoted_name result)) Value) ->
  aliases_kinded tenv ->
  ∀ tenv' : Typing_env.t,
    add_alias_of_new_variable tenv x Value s = Some tenv' ->
    aliases_kinded tenv'.
Proof.
  intros Hwf Hx Hs Hkind_x Hkind_s Hdemoted Hkinded tenv' Hadd.
  unfold add_alias_of_new_variable in Hadd.
  destruct (Typing_env.add_alias tenv (Var x) s) as [ [ | result | ] | ]
    eqn:Halias; try discriminate Hadd.
  injection Hadd as <-.
  apply replace_equation_aliases_kinded.
  - exact (Hdemoted result eq_refl).
  - exact (add_alias_aliases_kinded tenv (Var x) s result Value
             (well_formed_aliases_consistent tenv Hwf)
             (proj1 (is_canonical_b_iff _ _) Hx)
             (proj1 (is_canonical_b_iff _ _) Hs)
             Hkind_x Hkind_s Halias Hkinded).
Qed.

(* A closed [simple_of_kind] of a name. *)
Ltac of_kind := eexists; vm_compute; reflexivity.

(* The sixth premise of [alias_step_kinded], of a closed step. *)
Ltac demoted_of_kind :=
  let result := fresh "result" in
  let H := fresh "H" in
  intros result H; vm_compute in H; injection H as <-; of_kind.

Lemma env_p_kinded : aliases_kinded env_p.
Proof.
  apply replace_equation_aliases_kinded; [ of_kind | ].
  apply add_variable_definition_aliases_kinded;
    [ vm_compute; reflexivity | reflexivity | ].
  apply create_aliases_kinded.
Qed.

Lemma env_x0_kinded : aliases_kinded env_x0.
Proof.
  apply add_variable_definition_aliases_kinded;
    [ vm_compute; reflexivity | vm_compute; reflexivity | ].
  exact env_p_kinded.
Qed.

Lemma env_x_kinded : aliases_kinded env_x.
Proof.
  apply (alias_step_kinded env_x0 example_x (Var example_p));
    [ vm_compute; reflexivity | vm_compute; reflexivity
    | vm_compute; reflexivity | of_kind | of_kind | demoted_of_kind
    | exact env_x0_kinded | vm_compute; reflexivity ].
Qed.

Lemma env_c_kinded : aliases_kinded env_c.
Proof.
  apply replace_equation_aliases_kinded; [ of_kind | ].
  apply add_variable_definition_aliases_kinded;
    [ vm_compute; reflexivity | vm_compute; reflexivity | ].
  exact env_x_kinded.
Qed.

Lemma env_y0_kinded : aliases_kinded env_y0.
Proof.
  apply add_variable_definition_aliases_kinded;
    [ vm_compute; reflexivity | vm_compute; reflexivity | ].
  exact env_c_kinded.
Qed.

Lemma env_y_kinded : aliases_kinded env_y.
Proof.
  apply (alias_step_kinded env_y0 example_y (Var example_p));
    [ vm_compute; reflexivity | vm_compute; reflexivity
    | vm_compute; reflexivity | of_kind | of_kind | demoted_of_kind
    | exact env_y0_kinded | vm_compute; reflexivity ].
Qed.

(* ======================================================================== *)
(* The statement                                                            *)
(* ======================================================================== *)

Lemma env_y_levels_agree : levels_agree env_y.
Proof.
  intros n ty Hlookup.
  apply (keyed_lookup_in name_eqb name_eqb_eq) in Hlookup.
  vm_compute in Hlookup.
  repeat (destruct Hlookup as [ [= <- <-] | Hlookup ];
          [ eexists; vm_compute; reflexivity | ]).
  destruct Hlookup.
Qed.

Lemma env_y_fits : typing_env_fits env_y.
Proof.
  apply types_fit_b_fits.
  - split; [ vm_compute; reflexivity | exact env_y_levels_agree ].
  - exact env_y_kinded.
  - vm_compute. reflexivity.
Qed.

Theorem example_env_fits : example_env_fits_statement.
Proof.
  exists env_y.
  split; [ exact example_env_is_env_y | ].
  split; [ exact env_y_fits | ].
  split; [ vm_compute; reflexivity | ].
  split; [ exact (example_env_satisfied env_y example_env_is_env_y) | ].
  repeat split; vm_compute; reflexivity.
Qed.
