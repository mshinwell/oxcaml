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


(* The n-way join of types using the functions of the environment join.

   To be reviewed: the definition and the five statements of this
   file.

   [n_way_join_of_types] is the traversal of FlambdaJoinTypes.v given the
   three functions of FlambdaJoinEnv.v and the two tests of equality of
   FlambdaTypeEqualSpec.v: the join of types that the join of environments
   is to be given for its rounds. The statements put FlambdaJoinTypesSpec.v
   and FlambdaJoinEnvSpec.v together. For every fuel, the function:
   - meets [n_way_join_type_sound] (FlambdaJoinSpec.v) at [state_valid];
   - keeps the definitions of the state, with no premise;
   - meets [n_way_join_type_sound] at [state_true source]
     (FlambdaJoinStateSpec.v), which asks, among other conditions, that the
     equations of the target made so far hold at every input;
   - meets [n_way_join_type_equations_kinded] (FlambdaJoinSpec.v);
   - meets [n_way_join_type_well_formed]: under its premises, a known
     result type is well formed.

   Every statement but the second assumes [fresh_avoids] and
   [env_extension_eqb_sound] (FlambdaJoinEnvSpec.v) of the parameters
   [p], and [expand_head_sound] and
   [reduce_head_of_kind_naked_immediate_sound] (FlambdaJoinTypesSpec.v) of
   the arguments [expand_head] and [reduce_head_of_kind_naked_immediate].
   The third also assumes [parameters_type_eqb_sound], of the test of
   equality of types that the join of environments uses for itself; the
   fourth assumes [expand_head_equations_kinded], and the fifth
   [expand_head_well_formed].

   The README.md of middle_end/flambda2/rocq/ explains the terms contract
   and fuel. The proofs are in FlambdaJoinTypesWithEnvProofs.v, which
   needs no review. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaContainerTypesSpec
  FlambdaSemanticsSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaTypeEqualSpec FlambdaBindingTime
  FlambdaEnvAliases FlambdaTypingEnv FlambdaTypingEnvSpec
  FlambdaTypingEnvInvariantSpec FlambdaTypingEnvKindedSpec FlambdaJoinEnv
  FlambdaJoinSpec FlambdaJoinEnvSpec FlambdaJoinStateSpec FlambdaJoinTypes
  FlambdaJoinTypesSpec.
Import ListNotations.

(* [fuel_of_env] bounds the recursion of the three environment functions,
   and [fuel] bounds the depth of the type traversal. *)
Definition n_way_join_of_types (p : Join_env.parameters)
    (fuel_of_env : nat)
    (expand_head : Typing_env.t -> flambda_type -> option Expanded_type.t)
    (reduce_head_of_kind_naked_immediate :
       Typing_env.t -> head_of_kind_naked_immediate
       -> Or_bottom.t head_of_kind_naked_immediate)
    (fuel : nat) : Join_env.n_way_join_type :=
  n_way_join Join_env.joined_env (Join_env.n_way_join_simples p fuel_of_env)
    (Join_env.import_type p fuel_of_env)
    (Join_env.n_way_join_env_extension p fuel_of_env) expand_head
    reduce_head_of_kind_naked_immediate type_eqb block_shape_eqb fuel.

(* It meets the contract that the join of environments assumes of the
   join of types that it is given. *)
Definition n_way_join_of_types_sound_statement : Prop :=
  ∀ (p : Join_env.parameters) (fuel_of_env : nat)
    (expand_head : Typing_env.t -> flambda_type -> option Expanded_type.t)
    (reduce_head_of_kind_naked_immediate :
       Typing_env.t -> head_of_kind_naked_immediate
       -> Or_bottom.t head_of_kind_naked_immediate)
    (fuel : nat),
    fresh_avoids p ->
    env_extension_eqb_sound p ->
    expand_head_sound typing_env_invariant expand_head ->
    reduce_head_of_kind_naked_immediate_sound
      reduce_head_of_kind_naked_immediate ->
    n_way_join_type_sound typing_env_invariant Join_env.joined_env
      Join_env.definitions_of_existentials kind_in_target_env state_valid
      state_kinded
      (n_way_join_of_types p fuel_of_env expand_head
         reduce_head_of_kind_naked_immediate fuel).

(* It keeps the definitions of the state, at every state and for every
   list of types. *)
Definition n_way_join_of_types_keeps_definitions_statement : Prop :=
  ∀ (p : Join_env.parameters) (fuel_of_env : nat)
    (expand_head : Typing_env.t -> flambda_type -> option Expanded_type.t)
    (reduce_head_of_kind_naked_immediate :
       Typing_env.t -> head_of_kind_naked_immediate
       -> Or_bottom.t head_of_kind_naked_immediate)
    (fuel : nat),
    join_of_types_keeps_definitions
      (n_way_join_of_types p fuel_of_env expand_head
         reduce_head_of_kind_naked_immediate fuel).

(* For every source environment, the join meets [n_way_join_type_sound]
   with [state_true source] in place of [state_valid]. *)
Definition n_way_join_of_types_true_statement : Prop :=
  ∀ (source : Typing_env.t) (p : Join_env.parameters) (fuel_of_env : nat)
    (expand_head : Typing_env.t -> flambda_type -> option Expanded_type.t)
    (reduce_head_of_kind_naked_immediate :
       Typing_env.t -> head_of_kind_naked_immediate
       -> Or_bottom.t head_of_kind_naked_immediate)
    (fuel : nat),
    fresh_avoids p ->
    parameters_type_eqb_sound p ->
    env_extension_eqb_sound p ->
    expand_head_sound typing_env_invariant expand_head ->
    reduce_head_of_kind_naked_immediate_sound
      reduce_head_of_kind_naked_immediate ->
    n_way_join_type_sound typing_env_invariant Join_env.joined_env
      Join_env.definitions_of_existentials kind_in_target_env
      (state_true source) state_kinded
      (n_way_join_of_types p fuel_of_env expand_head
         reduce_head_of_kind_naked_immediate fuel).

(* It meets the contract for the names of the equations inside the
   type that it answers. *)
Definition n_way_join_of_types_equations_kinded_statement : Prop :=
  ∀ (p : Join_env.parameters) (fuel_of_env : nat)
    (expand_head : Typing_env.t -> flambda_type -> option Expanded_type.t)
    (reduce_head_of_kind_naked_immediate :
       Typing_env.t -> head_of_kind_naked_immediate
       -> Or_bottom.t head_of_kind_naked_immediate)
    (fuel : nat),
    fresh_avoids p ->
    env_extension_eqb_sound p ->
    expand_head_sound typing_env_invariant expand_head ->
    expand_head_equations_kinded expand_head ->
    reduce_head_of_kind_naked_immediate_sound
      reduce_head_of_kind_naked_immediate ->
    n_way_join_type_equations_kinded typing_env_invariant Join_env.joined_env
      kind_in_target_env state_valid state_kinded
      (n_way_join_of_types p fuel_of_env expand_head
         reduce_head_of_kind_naked_immediate fuel).

(* The type that it answers is well formed, if the types given are
   and the environments joined have well-formed types. *)
Definition n_way_join_of_types_well_formed_statement : Prop :=
  ∀ (p : Join_env.parameters) (fuel_of_env : nat)
    (expand_head : Typing_env.t -> flambda_type -> option Expanded_type.t)
    (reduce_head_of_kind_naked_immediate :
       Typing_env.t -> head_of_kind_naked_immediate
       -> Or_bottom.t head_of_kind_naked_immediate)
    (fuel : nat),
    fresh_avoids p ->
    env_extension_eqb_sound p ->
    expand_head_sound typing_env_invariant expand_head ->
    expand_head_well_formed expand_head ->
    reduce_head_of_kind_naked_immediate_sound
      reduce_head_of_kind_naked_immediate ->
    n_way_join_type_well_formed typing_env_invariant Join_env.joined_env
      state_valid state_kinded
      (n_way_join_of_types p fuel_of_env expand_head
         reduce_head_of_kind_naked_immediate fuel).
