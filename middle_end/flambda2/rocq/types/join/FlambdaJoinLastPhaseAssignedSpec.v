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

(* THE LAST PHASE OF THE TRANSCRIBED JOIN, WHERE THE NAMES WITHOUT A
   VALUE ARE GIVEN VALUES. The proof is in
   FlambdaJoinLastPhaseAssignedProofs.v.

   THIS FILE NAMES THE MODEL ONLY. It is beside
   FlambdaJoinLastPhaseCompletedSpec.v, whose
   [last_phase_satisfied_completed_statement] asks a completed valuation
   [tv'] of the valuation of the target [tv] at which both extensions
   of the last phase are true. No definition of the model is changed;
   one is added ([unvalued_assigned]).

   WHAT IS SAID HERE. Such a [tv'] is had from values for the names
   without a value alone: it is [tv ++ assign]. So the statement asks
   ([unvalued_assigned]) only an [assign] that gives values, at
   [tv ++ assign], to the names of the equations added that have none
   in [tv], each of its own types there.

   WHY NOTHING IS ASKED OF THE TYPES AT THE NAMES THAT HAVE A VALUE.
   Where a name of an equation added has a value in [tv], the model
   shows the equation true of that value at [tv]
   ([last_phase_adds_true], FlambdaJoinAddsSpec.v, from the valuation
   that satisfies the use and the run's three conditions). It stays
   true at [tv ++ assign], which has each value that [tv] has, since a
   type that a value has at a valuation it has at every valuation that
   keeps the values of the variables that had one
   ([type_satisfied_monotone], FlambdaTypeMeaningSpec.v: the meaning of
   a type never asks that a variable have none).

   [unvalued_assigned] ASKS, in full: [assign] gives no value to a
   variable that the use or the source knows ([known_to]); a value that
   it gives a variable that the last phase defines is of the kind of
   that variable; and for each equation added on a name that has no
   value in [tv], the name has a value at [tv ++ assign] of the type of
   the equation there.

   THE STATEMENT ([last_phase_satisfied_assigned_statement]):
   [last_phase_satisfied_completed_statement] with its premise on [tv']
   replaced by such an [assign]; the other premises and the conclusion
   are the same words. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList OxCamlOption.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaMapSpec
  FlambdaSemanticsSpec FlambdaClosuresSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaTypeWellFormedSpec FlambdaBindingTime
  FlambdaTypingEnv FlambdaTypingEnvSpec
  FlambdaTypingEnvInvariantSpec FlambdaTypingEnvKindedSpec FlambdaJoinEnv
  FlambdaJoinSpec FlambdaJoinEnvSpec FlambdaJoinStateSpec
  FlambdaJoinDefineSpec FlambdaJoinFitsSpec FlambdaJoinAddsSpec
  FlambdaJoinKindsSpec FlambdaJoinNamesSpec FlambdaTypeAliasKindsSpec
  FlambdaMeetGrammar FlambdaMeetEnv FlambdaMeet FlambdaMeetSpec
  FlambdaMeetEnvSpec FlambdaJoinMeet FlambdaJoinMeetSpec.
Import ListNotations.

(* ======================================================================== *)
(* Values for the names without one                                         *)
(* ======================================================================== *)

(* [assign] gives no value to a variable that the use or the source
   knows; a value that it gives a variable of [defined] is of the kind
   of that variable; and each name of an equation of [added] that has
   no value in [tv] has, at [tv ++ assign], a value of the type of that
   equation there. *)
Definition unvalued_assigned (statics : static_env) (s : Join_env.t)
    (use : Typing_env.t) (defined : list (variable * flambda_kind))
    (added : list (name * flambda_type)) (tv assign : env) : Prop :=
  (∀ x : variable, known_to s use x = true -> lookup x assign = None)
  ∧ (∀ (x : variable) (k : flambda_kind) (v : value),
       (x, k) ∈ defined -> lookup x assign = Some v -> kind_of_value v = k)
  ∧ (∀ (n : name) (ty : flambda_type),
       (n, ty) ∈ added ->
       value_of_name tv n = None ->
       ∃ v : value,
         value_of_name (tv ++ assign) n = Some v
         ∧ type_satisfied statics (tv ++ assign) v ty).

(* ======================================================================== *)
(* The last phase, at the values given                                      *)
(* ======================================================================== *)

(* [last_phase_satisfied_completed_statement]
   (FlambdaJoinLastPhaseCompletedSpec.v) with its premise on [tv']
   replaced by values for the names without one. *)
Definition last_phase_satisfied_assigned_statement : Prop :=
  ∀ (tenv : Typing_env.t) (fuel : nat) (source : Typing_env.t)
    (s : Join_env.t) (relations : Join_env.inverse_relations)
    (mh : meet_expanded_head) (menv menv1 target : Meet_env.t)
    (kept : list (variable * flambda_kind))
    (equations relation_equations : list (name * flambda_type))
    (definitions : finite_map (Simples_in_joined_envs.t * flambda_kind))
    (index : Index.t) (use : Typing_env.t) (statics : static_env)
    (valuation : env),
    state_true source s ->
    relations_hold s relations ->
    relations_nonempty relations ->
    state_scoped s ->
    state_kinded s ->
    joined_envs_are typing_env_invariant s ->
    joined_envs_are typing_env_kinded s ->
    symbols_of_joined_envs_in_source source s ->
    equations_kinded s ->
    relations_kinded s relations ->
    Meet_env.typing_env menv = source ->
    typing_env_fits (Meet_env.typing_env menv) ->
    (∀ x : variable,
       x ∈ names_to_avoid s ->
       among x (Meet_env.names_to_avoid menv) = true) ->
    last_phase_adds tenv fuel s relations kept equations relation_equations
      definitions ->
    let defined :=
      Bindings_in_target_env.imported_variables_in_order
        (Join_env.bindings s)
      ++ kept
    in
    let menv0 := variables_defined meet_env_functions menv defined in
    types_fit_otherwise (Meet_env.typing_env menv0)
      (equations ++ relation_equations) ->
    meet_expanded_head_keeps mh ->
    meet_expanded_head_sound mh ->
    Meet_env.add_env_extension menv0 (Env_extension equations) mh
    = Some menv1 ->
    Meet_env.add_env_extension menv1 (Env_extension relation_equations) mh
    = Some target ->
    Join_env.joined_env s index = Some use ->
    statics_valid statics ->
    typing_env_satisfied_strictly statics valuation source ->
    typing_env_satisfied_strictly statics valuation use ->
    tags_at s use statics valuation ->
    aliases_have_values s index use valuation ->
    relation_scrutinees_have_values s relations index use valuation ->
    let tv := target_valuation s index use valuation in
    (∃ assign : env,
       unvalued_assigned statics s use defined
         (equations ++ relation_equations) tv assign) ->
    ∃ valuation' : env,
      extended_from use valuation valuation'
      ∧ typing_env_satisfied_strictly statics valuation'
          (Meet_env.typing_env target)
      ∧ extended_from source valuation valuation'
      ∧ definitions_hold definitions index valuation valuation'.
