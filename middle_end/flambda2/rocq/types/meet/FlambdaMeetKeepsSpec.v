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


(* What the meet preserves about types and environments.

   This file is to be reviewed: two definitions and seven statements.
   The proofs are in FlambdaMeetKeepsProofs.v, which needs no review.

   The README.md of middle_end/flambda2/rocq/ explains the terms
   contract, fuel and the join that forgets. The contract of the meet of
   expanded types (FlambdaMeetSpec.v) has a half about values,
   [meet_expanded_head_sound], and a half about environments and types
   only, [meet_expanded_head_keeps]. For well-formed inputs, if the meet
   answers a type, the environment answered extends the one given and
   fits ([typing_env_fits]). The type fits the environment answered and
   has the kind of the inputs. Newly defined variables may not occur in
   terms. The main theorem (FlambdaMeetClosuresSpec.v) assumes
   [join_scoped_envs_sound], the contract of the join that the meet is
   given. Here [join_scoped_envs_keeps] asks for its conclusions about
   environments even when the meet given to the join is not assumed
   sound.

   With a join that has [join_scoped_envs_keeps] and choices that have
   the three values of [repaired_choices], the meet of expanded types has
   [meet_expanded_head_keeps] at every fuel, and the meet of types
   ([Meet.meet]) has [meet_keeps_well_formed]. Three ways of adding
   equations to a typing environment preserve fitting, kinds and known
   names, under the conditions on their inputs stated below. The two
   other parts of [meet_contract] that are not about values hold for
   every join, choices and fuel. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList OxCamlOption.
From OxCamlFlambda2 Require Import FlambdaTermLanguage
  FlambdaContainerTypesSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaBindingTime FlambdaTypingEnv FlambdaTypingEnvSpec
  FlambdaTypingEnvKindedSpec FlambdaMeetGrammar FlambdaExpandHead
  FlambdaMeetEnv FlambdaMeet FlambdaMeetSpec FlambdaMeetEnvSpec
  FlambdaMeetExamplesSpec.
Import ListNotations.

(* The half of the contract of the join ([join_scoped_envs_sound],
   FlambdaMeetSpec.v) that is not about values: its premises without
   [meet_expanded_head_sound], and its conclusions without the first. *)
Definition join_scoped_envs_keeps (join : join_scoped_envs) : Prop :=
  ∀ (meet_head : meet_expanded_head) (initial_env result : Meet_env.t)
    (scoped_envs : list Typing_env.t),
    let initial_tenv := Meet_env.typing_env initial_env in
    meet_expanded_head_keeps meet_head ->
    typing_env_fits initial_tenv ->
    (∀ scoped_env : Typing_env.t,
      scoped_env ∈ scoped_envs -> scoped_env_of initial_tenv scoped_env) ->
    scoped_envs_agree scoped_envs ->
    join meet_head (Typing_env.current_scope initial_tenv) initial_env
      initial_tenv scoped_envs
    = Some result ->
    meet_env_extends initial_env result
    ∧ typing_env_fits (Meet_env.typing_env result)
    ∧ (∀ x : variable,
        Typing_env.mem None (Meet_env.typing_env result) (Name_var x)
        = true ->
        Typing_env.mem None initial_tenv (Name_var x) = false ->
        (∀ scoped_env : Typing_env.t,
          scoped_env ∈ scoped_envs ->
          Typing_env.mem None scoped_env (Name_var x) = false) ->
        among x (Meet_env.names_to_avoid initial_env) = false
        ∧ among x (Meet_env.names_to_avoid result) = true)
    ∧ (∀ x : variable,
        Typing_env.mem None (Meet_env.typing_env result) (Name_var x)
        = true ->
        Typing_env.mem None initial_tenv (Name_var x) = false ->
        Typing_env.mem (Some Name_mode.normal) (Meet_env.typing_env result)
          (Name_var x)
        = false)
    ∧ ∀ (scoped_env : Typing_env.t) (s : simple) (kind : flambda_kind),
        scoped_env ∈ scoped_envs ->
        Typing_env.mem_simple None (Meet_env.typing_env result) s = true ->
        simple_of_kind scoped_env s kind ->
        simple_of_kind (Meet_env.typing_env result) s kind.

(* ======================================================================== *)
(* Statements                                                               *)
(* ======================================================================== *)

(* With a join that has [join_scoped_envs_keeps] and choices with the
   three values of [repaired_choices], the meet of expanded types has
   [meet_expanded_head_keeps], whatever the fuel. *)
Definition meet_expanded_head_fuel_keeps_statement : Prop :=
  ∀ (join : join_scoped_envs) (choices : meet_choices) (fuel : nat),
    join_scoped_envs_keeps join ->
    (* CR-someday mshinwell: These premises on the choices leave out the
       compiler's choices ([compiler_choices], FlambdaMeet.v). *)
    type_of_get_tag_scrutinee choices = immediate_or_blocks_with_these_tags ->
    define_again choices = false ->
    lift_variables_of_single_case choices = true ->
    meet_expanded_head_keeps (Meet.meet_expanded_head join choices fuel).

(* The statement above holds at [repaired_choices], the choices that the
   contract is proved of. *)
Definition meet_expanded_head_repaired_keeps_statement : Prop :=
  ∀ (join : join_scoped_envs) (fuel : nat),
    join_scoped_envs_keeps join ->
    meet_expanded_head_keeps
      (Meet.meet_expanded_head join repaired_choices fuel).

(* The join that forgets has [join_scoped_envs_keeps], so the meet with
   it has [meet_expanded_head_keeps], with no premise. *)
Definition forgetful_join_keeps_statement : Prop :=
  join_scoped_envs_keeps forgetful_join.

Definition meet_with_forgetful_join_keeps_statement : Prop :=
  ∀ fuel : nat,
    meet_expanded_head_keeps
      (Meet.meet_expanded_head forgetful_join repaired_choices fuel).

(* With such a join and such choices, the meet of types has
   [meet_keeps_well_formed] (FlambdaMeetSpec.v): what it answers may be
   met again. *)
Definition meet_of_types_keeps_statement : Prop :=
  ∀ (join : join_scoped_envs) (choices : meet_choices) (fuel : nat),
    join_scoped_envs_keeps join ->
    type_of_get_tag_scrutinee choices = immediate_or_blocks_with_these_tags ->
    define_again choices = false ->
    lift_variables_of_single_case choices = true ->
    meet_keeps_well_formed (Meet.meet join choices fuel).

(* The two other parts of [meet_contract] that are not about values
   hold of the meet of types whatever the join, the choices and the
   fuel. *)
Definition meet_of_types_kinds_statement : Prop :=
  ∀ (join : join_scoped_envs) (choices : meet_choices) (fuel : nat),
    meet_kinds (Meet.meet join choices fuel)
    ∧ meet_bottom_env (Meet.meet join choices fuel).

(* ======================================================================== *)
(* Adding to a typing environment                                           *)
(* ======================================================================== *)

(* The environment answered fits. Types that fit the environment given
   still fit, simples keep their kinds, and names known to the
   environment given remain known. *)
Definition typing_env_kept (tenv tenv' : Typing_env.t) : Prop :=
  typing_env_fits tenv'
  ∧ (∀ ty : flambda_type, type_fits tenv ty -> type_fits tenv' ty)
  ∧ (∀ (s : simple) (kind : flambda_kind),
      simple_of_kind tenv s kind -> simple_of_kind tenv' s kind)
  ∧ ∀ n : name,
      Typing_env.mem None tenv n = true ->
      Typing_env.mem None tenv' n = true.

(* Given a meet with [meet_expanded_head_keeps], adding an equation, an
   extension or equations on parameters gives [typing_env_kept] if the
   call succeeds, the inputs fit and each equation name has the kind of
   its type. *)
(* CR-someday mshinwell: [Flambda2_types.add_relation] (FlambdaMeet.v) and
   the three functions made of it, which add relations, are left out: no
   statement says that they give [typing_env_kept]. *)
Definition typing_env_functions_keep_statement : Prop :=
  ∀ (join : join_scoped_envs) (choices : meet_choices) (fuel : nat),
    meet_expanded_head_keeps (Meet.meet_expanded_head join choices fuel) ->
    (∀ (tenv tenv' : Typing_env.t) (n : name) (ty : flambda_type),
       (* CR-someday mshinwell: These three results cover only calls with
          fitting inputs in which each equation name has the kind of its
          type. *)
       typing_env_fits tenv ->
       type_fits tenv ty ->
       simple_of_kind tenv (simple_of_name n) (kind ty) ->
       Flambda2_types.add_equation join choices fuel tenv n ty = Some tenv' ->
       typing_env_kept tenv tenv')
    ∧ (∀ (tenv tenv' : Typing_env.t) (extension : env_extension),
         typing_env_fits tenv ->
         env_extension_fits tenv extension ->
         env_extension_kinded tenv extension ->
         Flambda2_types.add_env_extension join choices fuel tenv extension
         = Some tenv' ->
         typing_env_kept tenv tenv')
    ∧ (∀ (tenv tenv' : Typing_env.t)
         (params : list (variable * flambda_kind))
         (param_types : list flambda_type),
         typing_env_fits tenv ->
         Forall2
           (fun (param : variable * flambda_kind) (ty : flambda_type) =>
              type_fits tenv ty
              ∧ simple_of_kind tenv (Var (fst param)) (kind ty))
           params param_types ->
         Flambda2_types.add_equations_on_params join choices fuel tenv
           params param_types
         = Some tenv' ->
         typing_env_kept tenv tenv').
