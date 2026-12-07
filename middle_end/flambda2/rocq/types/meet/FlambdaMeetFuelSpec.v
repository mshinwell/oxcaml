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

(* The contracts of the meet of expanded types and of the meet of types.

   This file is to be reviewed: the statements, which are about
   [meet_expanded_head_step], [Meet.meet_expanded_head] and [Meet.meet]
   of FlambdaMeet.v. The proofs are in FlambdaMeetFuelProofs.v, which
   needs no review.

   [Meet.meet_expanded_head], the meet of two types that are not aliases,
   is [meet_expanded_head_step] of itself at one less fuel, and [None] at
   zero. Its contracts are [meet_expanded_head_keeps] and
   [meet_expanded_head_sound] (FlambdaMeetSpec.v). The statements are:
   - [meet_expanded_head_step_ok_statement]: if a meet has its contracts,
     [meet_expanded_head_other_kinds] (FlambdaMeetImmediateSpec.v) and
     [value_heads_right], the step made of it has its contracts;
   - [meet_expanded_head_fuel_ok_statement]: if [value_heads_right] holds
     of every meet that has its contracts and
     [meet_expanded_head_other_kinds], [Meet.meet_expanded_head] has its
     contracts at every fuel;
   - [meet_of_fuel_contract_statement]: at a fuel at which it has them,
     [Meet.meet] has [meet_contract];
   - [meet_to_prove_contract_statement]: under the premise of the second
     with [repaired_choices], [meet_to_prove] has it at every fuel;
   - [typing_env_functions_sound_statement]: at such a fuel, the three
     functions of flambda2_types.ml that add to a typing environment have
     their contracts, the third only for parameters that are known.

   The first two also assume that the choices give a [Get_tag] scrutinee
   its true type, [immediate_or_blocks_with_these_tags]. The README.md of
   middle_end/flambda2/rocq/ explains the terms contract and fuel. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList OxCamlOption.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaContainerTypesSpec
  FlambdaSemanticsSpec FlambdaClosuresSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaBindingTime FlambdaEnvAliases
  FlambdaEnvAliasesSpec FlambdaTypingEnv FlambdaTypingEnvSpec
  FlambdaMeetGrammar FlambdaExpandHead FlambdaMeetEnv FlambdaMeet
  FlambdaMeetSpec FlambdaMeetStepsSpec FlambdaMeetImmediateSpec.
Import ListNotations.

(* The contract of [meet_head_of_kind_value] made with [mh]: [part_meet_ok]
   (FlambdaMeetStepsSpec.v) for every value [v]; a head fits ([type_fits])
   and holds of [v] when the type made of it does. *)
Definition value_heads_right (join : join_scoped_envs)
    (choices : meet_choices) (mh : meet_expanded_head) : Prop :=
  ∀ v : value,
    part_meet_ok
      (fun (tenv : Typing_env.t) (head : head_of_kind_value) =>
         type_fits tenv (Type_value (Ok (No_alias head))))
      (fun (statics : static_env) (valuation : env)
           (head : head_of_kind_value) =>
         type_satisfied statics valuation v (Type_value (Ok (No_alias head))))
      (meet_head_of_kind_value join choices mh).

(* With the [Get_tag] choice shown, if [mh] has its contracts,
   [meet_expanded_head_other_kinds] and [value_heads_right], the step made
   of it has its contracts. *)
Definition meet_expanded_head_step_ok_statement : Prop :=
  ∀ (join : join_scoped_envs) (choices : meet_choices)
    (mh : meet_expanded_head),
    type_of_get_tag_scrutinee choices = immediate_or_blocks_with_these_tags ->
    meet_expanded_head_keeps mh ->
    meet_expanded_head_sound mh ->
    meet_expanded_head_other_kinds mh ->
    value_heads_right join choices mh ->
    meet_expanded_head_keeps (meet_expanded_head_step join choices mh)
    ∧ meet_expanded_head_sound (meet_expanded_head_step join choices mh).

(* With the same [Get_tag] choice, if every [mh] that has its contracts
   and [meet_expanded_head_other_kinds] has [value_heads_right],
   [Meet.meet_expanded_head] has its contracts at every fuel. *)
Definition meet_expanded_head_fuel_ok_statement : Prop :=
  ∀ (join : join_scoped_envs) (choices : meet_choices),
    type_of_get_tag_scrutinee choices = immediate_or_blocks_with_these_tags ->
    (∀ mh : meet_expanded_head,
       meet_expanded_head_keeps mh ->
       meet_expanded_head_sound mh ->
       meet_expanded_head_other_kinds mh ->
       value_heads_right join choices mh) ->
    ∀ fuel : nat,
      meet_expanded_head_keeps (Meet.meet_expanded_head join choices fuel)
      ∧ meet_expanded_head_sound (Meet.meet_expanded_head join choices fuel).

(* [Meet.meet] has [meet_contract] at a fuel at which the meet of
   expanded types has its contracts. *)
Definition meet_of_fuel_contract_statement : Prop :=
  ∀ (join : join_scoped_envs) (choices : meet_choices) (fuel : nat),
    meet_expanded_head_keeps (Meet.meet_expanded_head join choices fuel) ->
    meet_expanded_head_sound (Meet.meet_expanded_head join choices fuel) ->
    meet_contract (Meet.meet join choices fuel).

(* If every [mh] that has its contracts and
   [meet_expanded_head_other_kinds] has [value_heads_right] with
   [repaired_choices], [meet_to_prove] has [meet_contract] at every fuel. *)
Definition meet_to_prove_contract_statement : Prop :=
  ∀ join : join_scoped_envs,
    (∀ mh : meet_expanded_head,
       meet_expanded_head_keeps mh ->
       meet_expanded_head_sound mh ->
       meet_expanded_head_other_kinds mh ->
       value_heads_right join repaired_choices mh) ->
    ∀ fuel : nat, meet_contract (meet_to_prove join fuel).

(* ======================================================================== *)
(* Adding to a typing environment                                           *)
(* ======================================================================== *)

(* [add_equations_on_params_sound] (FlambdaMeetSpec.v) for parameters
   that the environment knows. *)
(* CR mshinwell: the contract of FlambdaMeetSpec.v does not suppose
   that the environment knows the parameters, and what is proved
   supposes it. Without it the contract is in doubt, and not only
   unproved: the equations are added one parameter after the other,
   and the meet for one parameter may define a variable (the join
   makes variables); nothing keeps it from being a later parameter
   that the environment did not know, which then has in the valuation
   answered the value that the join's contract gives it, and not the
   value that the premise speaks of. Simplify defines the parameters
   before it adds their equations. Either the contract takes the
   premise, or it is shown that no such variable is made. For one
   name ([Typing_env.add_equation]) the contract is proved as it is:
   on a name that the environment does not know the function does
   nothing, or does not answer. *)
Definition add_equations_on_params_sound_where_known
    (add_equations_on_params : add_equations_on_params_function) : Prop :=
  ∀ (statics : static_env) (valuation : env) (tenv tenv' : Typing_env.t)
    (params : list (variable * flambda_kind))
    (param_types : list flambda_type),
    typing_env_fits tenv ->
    (∀ ty : flambda_type, ty ∈ param_types -> type_fits tenv ty) ->
    (∀ param : variable * flambda_kind,
       param ∈ params ->
       Typing_env.mem None tenv (Name_var (fst param)) = true) ->
    statics_valid statics ->
    typing_env_satisfied_strictly statics valuation tenv ->
    Forall2
      (fun (param : variable * flambda_kind) (ty : flambda_type) =>
         ∃ v : value,
           lookup (fst param) valuation = Some v
           ∧ type_satisfied statics valuation v ty)
      params param_types ->
    add_equations_on_params tenv params param_types = Some tenv' ->
    ∃ valuation' : env,
      extended_from tenv valuation valuation'
      ∧ typing_env_satisfied_strictly statics valuation' tenv'
      ∧ keeps_equations_valued tenv tenv' valuation valuation'.

(* The three functions have their contracts at a fuel at which the meet
   of expanded types has its own, [Flambda2_types.add_equations_on_params]
   only for parameters that the environment knows. *)
Definition typing_env_functions_sound_statement : Prop :=
  ∀ (join : join_scoped_envs) (choices : meet_choices) (fuel : nat),
    meet_expanded_head_keeps (Meet.meet_expanded_head join choices fuel) ->
    meet_expanded_head_sound (Meet.meet_expanded_head join choices fuel) ->
    add_equation_sound (Flambda2_types.add_equation join choices fuel)
    ∧ add_env_extension_sound
        (Flambda2_types.add_env_extension join choices fuel)
    ∧ add_equations_on_params_sound_where_known
        (Flambda2_types.add_equations_on_params join choices fuel).
