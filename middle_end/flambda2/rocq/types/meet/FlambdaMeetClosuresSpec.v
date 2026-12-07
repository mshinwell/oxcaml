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

(* The meet of the rows of closures, and the contract of [meet_to_prove].

   This file is to be reviewed: the statements. The proofs are in
   FlambdaMeetClosuresProofs.v, which needs no review. The README.md of
   middle_end/flambda2/rocq/ explains the terms contract, transcribed meet
   and fuel.

   - [meet_row_like_for_closures_ok_statement]: the meet of the rows of two
     sets of closures has [type_part_meet_ok] (FlambdaMeetHeadsSpec.v) at
     the type of closures of a row ([create_closures]). It is
     [meet_row_like_for_closures_right] (FlambdaMeetRowLikeSpec.v), whose
     conclusion is the closure-row premise of [meet_value_heads_ok_statement].
     It assumes the contract of the join, the two contracts of the meet of
     expanded types, and two choices: a known variable is not defined again,
     and the result defines the variables of a single case that is kept.
   - [meet_to_prove_sound_statement]: [transcription_sound meet_to_prove]
     (FlambdaMeetSpec.v): with a join that has [join_scoped_envs_sound],
     [meet_to_prove] has [meet_contract] at every fuel.
   - [typing_env_functions_of_meet_to_prove_statement]: with such a join,
     [Flambda2_types.add_equation] and [Flambda2_types.add_env_extension]
     made of that meet have their contracts of FlambdaMeetSpec.v, and
     [Flambda2_types.add_equations_on_params] has its contract for
     parameters that the environment knows (FlambdaMeetFuelSpec.v says why).
   - [meet_to_prove_expanded_heads_statement]: with such a join, the meet of
     expanded types of [meet_to_prove] has its two contracts at every fuel.
     They supply the premises of [meet_of_fuel_contract_statement] and
     [typing_env_functions_sound_statement] (FlambdaMeetFuelSpec.v). *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList OxCamlOption.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaContainerTypesSpec
  FlambdaSemanticsSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaTypeWellFormedSpec FlambdaBindingTime
  FlambdaEnvAliases FlambdaEnvAliasesSpec FlambdaTypingEnv
  FlambdaTypingEnvSpec FlambdaTypingEnvKindedSpec FlambdaMeetGrammar
  FlambdaExpandHead FlambdaMeetEnv FlambdaMeet FlambdaMeetSpec
  FlambdaMeetStepsSpec FlambdaMeetEnvSpec FlambdaMeetScopesSpec
  FlambdaMeetProductsSpec FlambdaMeetHeadsSpec FlambdaMeetRowLikeSpec
  FlambdaMeetImmediateSpec FlambdaMeetFuelSpec.
Import ListNotations.

(* The meet of the rows of two sets of closures has [type_part_meet_ok] at
   the type of closures, for every value. *)
Definition meet_row_like_for_closures_ok_statement : Prop :=
  ∀ (join : join_scoped_envs) (choices : meet_choices)
    (mh : meet_expanded_head) (v : value),
    join_scoped_envs_sound join ->
    (* CR-someday mshinwell: these two premises leave out the compiler's
       choices ([compiler_choices], FlambdaMeet.v), which define again a
       variable that the environment knows and do not lift the variables of
       a single case. *)
    define_again choices = false ->
    lift_variables_of_single_case choices = true ->
    meet_expanded_head_keeps mh ->
    meet_expanded_head_sound mh ->
    type_part_meet_ok (create_closures Alloc_mode.Heap) v
      (meet_row_like_for_closures join choices mh).

(* With [repaired_choices] and a join that has its contract, the
   transcribed meet has [meet_contract] at every fuel. *)
Definition meet_to_prove_sound_statement : Prop :=
  transcription_sound meet_to_prove.

(* With a join that has its contract, the functions that add to a typing
   environment, made of that meet, have their contracts, whatever the
   fuel. *)
Definition typing_env_functions_of_meet_to_prove_statement : Prop :=
  ∀ (join : join_scoped_envs) (fuel : nat),
    join_scoped_envs_sound join ->
    add_equation_sound (Flambda2_types.add_equation join repaired_choices fuel)
    ∧ add_env_extension_sound
        (Flambda2_types.add_env_extension join repaired_choices fuel)
    ∧ add_equations_on_params_sound_where_known
        (Flambda2_types.add_equations_on_params join repaired_choices fuel).

(* With a join that has its contract, the meet of expanded types of
   [meet_to_prove] has its two contracts, whatever the fuel. *)
Definition meet_to_prove_expanded_heads_statement : Prop :=
  ∀ (join : join_scoped_envs) (fuel : nat),
    join_scoped_envs_sound join ->
    meet_expanded_head_keeps
      (Meet.meet_expanded_head join repaired_choices fuel)
    ∧ meet_expanded_head_sound
        (Meet.meet_expanded_head join repaired_choices fuel).
