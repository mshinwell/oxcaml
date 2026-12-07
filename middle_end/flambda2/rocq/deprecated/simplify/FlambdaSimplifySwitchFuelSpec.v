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

(* The fuel of the meet that the slices of a [Switch] need.

   This file is to be reviewed: the definitions and the statements.
   The slices are [simplify_switch] (FlambdaSimplifySwitchSpec.v),
   [simplify_switch_arms] (FlambdaSimplifySwitchArmsSpec.v) and
   [simplify_switch_merging] (FlambdaSimplifySwitchMergeSpec.v), each a
   part of the compiler's [simplify_switch] that takes a meet as a
   parameter. Unlike the compiler's meet, the model's meet [Meet.meet]
   takes fuel and may answer nothing when the fuel runs out. The
   statements give the fuel beyond which more fuel does not change what
   the slices answer. What it is for the fuel to be enough is
   FlambdaMeetTerminationSpec.v. The proofs are in
   FlambdaSimplifySwitchFuelProofs.v, which needs no review.

   The bound of two units assumes, as FlambdaMeetRelationFuelSpec.v
   does, that every type of kind value of the environment is an alias
   or has no extension, that its aliases are consistent, that the
   choices of the meet give a bare shape of kind value for [Get_tag],
   and that the join, given one or more copies of the input typing
   environment with only the scope incremented, answers the same typing
   environment ([join_of_nothing]). It assumes nothing of the scrutinee.
   The bound of one unit assumes consistent aliases and
   [scrutinee_has flat_type]. The README.md of middle_end/flambda2/rocq/
   explains the term fuel. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList OxCamlOption.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaContainerTypesSpec
  FlambdaSemanticsSpec FlambdaCseSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar FlambdaBindingTime
  FlambdaEnvAliases FlambdaEnvAliasesSpec FlambdaTypingEnv FlambdaMeetGrammar
  FlambdaExpandHead FlambdaMeetEnv FlambdaMeet FlambdaMeetSpec
  FlambdaMeetTerminationSpec FlambdaMeetDepthSpec FlambdaMeetRelationFuelSpec
  FlambdaSimplifyPrimitivesSpec FlambdaSimplifySwitchSpec
  FlambdaSimplifySwitchArmsSpec FlambdaSimplifySwitchMergeSpec.
From OxCamlFlambda2Types Require FlambdaMeetExamplesSpec FlambdaJoinEnv
  FlambdaJoinMeet.
Import ListNotations.

(* ======================================================================== *)
(* The meets that the slices use                                            *)
(* ======================================================================== *)

(* Two meets agree on the arms: for each number, they answer the same on
   the type that the environment answers for the scrutinee and the type
   of the number. Where it answers no type, the slices answer nothing. *)
Definition arm_meets_agree (meet meet' : meet_function) (tenv : Typing_env.t)
    (scrutinee : simple) : Prop :=
  ∀ (scrutinee_ty : flambda_type) (canonical : simple) (i : Z),
    Typing_env.type_simple_in_term_exn tenv (Some Name_mode.normal) scrutinee
    = Some (Some (scrutinee_ty, canonical)) ->
    meet tenv scrutinee_ty (this_naked_immediate i)
    = meet' tenv scrutinee_ty (this_naked_immediate i).

(* The three slices ask for no other meet: with two meets that agree on
   the arms, each slice answers the same. *)
Definition slices_of_agreeing_meets_statement : Prop :=
  ∀ (meet meet' : meet_function) (rewrite : apply_cont_rewrite)
    (known : computed) (fresh : list variable) (tenv : Typing_env.t)
    (scrutinee : simple) (arms : list (Z * apply_cont)),
    arm_meets_agree meet meet' tenv scrutinee ->
    simplify_switch meet tenv scrutinee arms
    = simplify_switch meet' tenv scrutinee arms
    ∧ simplify_switch_arms meet rewrite tenv scrutinee arms
      = simplify_switch_arms meet' rewrite tenv scrutinee arms
    ∧ simplify_switch_merging meet rewrite known fresh tenv scrutinee arms
      = simplify_switch_merging meet' rewrite known fresh tenv scrutinee arms.

(* ======================================================================== *)
(* Every scrutinee                                                          *)
(* ======================================================================== *)

(* From two units of fuel on, the meet agrees on the arms with the meet
   of two units, whatever the scrutinee and its type. *)
Definition switch_fuel_statement : Prop :=
  ∀ (join : join_scoped_envs) (choices : meet_choices) (tenv : Typing_env.t)
    (scrutinee : simple) (fuel : nat),
    join_of_nothing join ->
    get_tag_shapes choices ->
    (* CR-someday mshinwell: [values_extension_free tenv] leaves out the
       environments in which a type of kind value is not an alias and has
       an extension. The three statements below that assume it do too. *)
    values_extension_free tenv ->
    aliases_consistent (Typing_env.aliases tenv) ->
    2 <= fuel ->
    arm_meets_agree (Meet.meet join choices fuel) (Meet.meet join choices 2)
      tenv scrutinee.

(* The environment that the meet for an arm answers again satisfies
   [values_extension_free] and [aliases_consistent]. So a [Switch] in the
   environment of an arm is under the same premises. *)
Definition switch_arm_keeps_statement : Prop :=
  ∀ (join : join_scoped_envs) (choices : meet_choices)
    (tenv tenv' : Typing_env.t) (scrutinee : simple) (fuel : nat)
    (scrutinee_ty ty : flambda_type) (canonical : simple) (i : Z),
    join_of_nothing join ->
    get_tag_shapes choices ->
    values_extension_free tenv ->
    aliases_consistent (Typing_env.aliases tenv) ->
    2 <= fuel ->
    Typing_env.type_simple_in_term_exn tenv (Some Name_mode.normal) scrutinee
    = Some (Some (scrutinee_ty, canonical)) ->
    Meet.meet join choices fuel tenv scrutinee_ty (this_naked_immediate i)
    = Some (Or_bottom.Ok (ty, tenv')) ->
    values_extension_free tenv'
    ∧ aliases_consistent (Typing_env.aliases tenv').

(* So each of the three slices answers the same from two units of fuel
   on. *)
Definition switch_slices_fuel_statement : Prop :=
  ∀ (join : join_scoped_envs) (choices : meet_choices)
    (rewrite : apply_cont_rewrite) (known : computed) (fresh : list variable)
    (tenv : Typing_env.t) (scrutinee : simple) (arms : list (Z * apply_cont))
    (fuel : nat),
    join_of_nothing join ->
    get_tag_shapes choices ->
    values_extension_free tenv ->
    aliases_consistent (Typing_env.aliases tenv) ->
    2 <= fuel ->
    simplify_switch (Meet.meet join choices fuel) tenv scrutinee arms
    = simplify_switch (Meet.meet join choices 2) tenv scrutinee arms
    ∧ simplify_switch_arms (Meet.meet join choices fuel) rewrite tenv
        scrutinee arms
      = simplify_switch_arms (Meet.meet join choices 2) rewrite tenv scrutinee
          arms
    ∧ simplify_switch_merging (Meet.meet join choices fuel) rewrite known
        fresh tenv scrutinee arms
      = simplify_switch_merging (Meet.meet join choices 2) rewrite known fresh
          tenv scrutinee arms.

(* The same for [FlambdaJoinMeet.model_meet] with fuel for the join of
   environments: two fuels that differ only in the fuel of the meet, two
   units or more in both, give meets that agree on the arms. *)
Definition model_switch_fuel_statement : Prop :=
  ∀ (join_choices : FlambdaJoinEnv.Join_env.choices) (choices : meet_choices)
    (join_depth : nat) (fuel fuel' : FlambdaJoinMeet.fuels)
    (tenv : Typing_env.t) (scrutinee : simple),
    FlambdaJoinMeet.fuel_of_env fuel <> 0%nat ->
    FlambdaJoinMeet.fuel_of_env fuel' = FlambdaJoinMeet.fuel_of_env fuel ->
    FlambdaJoinMeet.fuel_of_types fuel' = FlambdaJoinMeet.fuel_of_types fuel ->
    2 <= FlambdaJoinMeet.fuel_of_meet fuel ->
    2 <= FlambdaJoinMeet.fuel_of_meet fuel' ->
    get_tag_shapes choices ->
    values_extension_free tenv ->
    aliases_consistent (Typing_env.aliases tenv) ->
    arm_meets_agree
      (FlambdaJoinMeet.model_meet join_choices choices join_depth fuel)
      (FlambdaJoinMeet.model_meet join_choices choices join_depth fuel')
      tenv scrutinee.

(* ======================================================================== *)
(* A scrutinee whose type is flat                                           *)
(* ======================================================================== *)

(* The type that the environment answers for the scrutinee, if any, is
   an alias whose canonical element is a canonical name, and the type
   that the environment has for that name satisfies [P]. *)
Definition scrutinee_has (P : flambda_type -> Prop) (tenv : Typing_env.t)
    (scrutinee : simple) : Prop :=
  ∀ (scrutinee_ty : flambda_type) (canonical : simple),
    Typing_env.type_simple_in_term_exn tenv (Some Name_mode.normal) scrutinee
    = Some (Some (scrutinee_ty, canonical)) ->
    ∃ (n : name) (ty : flambda_type),
      is_canonical (Typing_env.aliases tenv) (simple_of_name n)
      ∧ Typing_env.get_alias_then_canonical_simple_exn tenv
          (Some Name_mode.in_types) None scrutinee_ty
        = Some (Some (simple_of_name n))
      ∧ Typing_env.find tenv n (Some (kind scrutinee_ty)) = Some ty
      ∧ P ty.

(* A type that is not an alias is flat ([flat]) when it is unknown or
   bottom, or its head is of naked numbers, recursion information or a
   region, or of naked immediates with no inverse relation. *)
Definition flat_type (ty : flambda_type) : Prop :=
  ∃ e : Expanded_type.t,
    Expanded_type.of_non_alias_type ty = Some e ∧ flat e = true.

(* Under consistent aliases, the meets agree on the arms from one unit
   of fuel on, for a scrutinee whose type is an alias of a canonical
   name whose type is flat. *)
Definition flat_switch_fuel_statement : Prop :=
  ∀ (join : join_scoped_envs) (choices : meet_choices) (tenv : Typing_env.t)
    (scrutinee : simple) (fuel : nat),
    aliases_consistent (Typing_env.aliases tenv) ->
    scrutinee_has flat_type tenv scrutinee ->
    1 <= fuel ->
    arm_meets_agree (Meet.meet join choices fuel) (Meet.meet join choices 1)
      tenv scrutinee.

(* ======================================================================== *)
(* Two examples                                                             *)
(* ======================================================================== *)

(* The environment after [let tag = Get_tag p] of
   FlambdaMeetExamplesSpec.v, and a [Switch] on [tag]: the first slice
   answers the same from two units of fuel on, whatever the arms. *)
Definition example_switch_fuel_statement : Prop :=
  ∀ (join : join_scoped_envs) (choices : meet_choices) (fuel : nat)
    (arms : list (Z * apply_cont)),
    join_of_nothing join ->
    get_tag_shapes choices ->
    2 <= fuel ->
    simplify_switch (Meet.meet join choices fuel)
      FlambdaMeetExamplesSpec.example_get_tag_env
      (Var FlambdaMeetExamplesSpec.example_tag) arms
    = simplify_switch (Meet.meet join choices 2)
        FlambdaMeetExamplesSpec.example_get_tag_env
        (Var FlambdaMeetExamplesSpec.example_tag) arms.

(* The environment that the meet for the arm for 1 of a [Switch] on [tag]
   answers in [example_two_relations_env] (FlambdaMeetRelationFuelSpec.v),
   where [tag] is the result of [Get_tag] and of [Is_int]. *)
Definition example_arm_env : option Typing_env.t :=
  match
    Meet.meet FlambdaMeetExamplesSpec.forgetful_join repaired_choices 2
      example_two_relations_env FlambdaMeetExamplesSpec.example_tag_type
      (this_naked_immediate 1)
  with
  | Some (Or_bottom.Ok (_, tenv')) => Some tenv'
  | Some Or_bottom.Bottom | None => None
  end.

(* That environment exists and gives [tag] the type of the constant 1.
   In it the first slice answers the same from two units of fuel on,
   whatever the arms. With the join that forgets, [repaired_choices] and
   two units, it makes of arms for 0 and 1 the [Apply_cont] for 1. *)
Definition example_switch_under_arm_statement : Prop :=
  ∃ tenv' : Typing_env.t,
    example_arm_env = Some tenv'
    ∧ Typing_env.type_simple_in_term_exn tenv' (Some Name_mode.normal)
        (Var FlambdaMeetExamplesSpec.example_tag)
      = Some (Some (this_naked_immediate 1, Const (Naked_immediate 1)))
    ∧ (∀ (join : join_scoped_envs) (choices : meet_choices) (fuel : nat)
         (arms : list (Z * apply_cont)),
        join_of_nothing join ->
        get_tag_shapes choices ->
        2 <= fuel ->
        simplify_switch (Meet.meet join choices fuel) tenv'
          (Var FlambdaMeetExamplesSpec.example_tag) arms
        = simplify_switch (Meet.meet join choices 2) tenv'
            (Var FlambdaMeetExamplesSpec.example_tag) arms)
    ∧ ∀ ac0 ac1 : apply_cont,
        simplify_switch
          (Meet.meet FlambdaMeetExamplesSpec.forgetful_join repaired_choices 2)
          tenv' (Var FlambdaMeetExamplesSpec.example_tag)
          [(0%Z, ac0); (1%Z, ac1)]
        = Some (Apply_cont ac1).
