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

(* The last phase of the transcribed join at a completed target valuation.
   Both statements of the file have the premises of
   [last_phase_satisfied_statement] (join/FlambdaJoinMeetSpec.v) other
   than its last. That one asks that the name of each equation that the
   last phase adds have a value in [tv], the valuation of the target that
   the state gives for one use of the join ([target_valuation],
   FlambdaJoinStateSpec.v).

   [last_phase_satisfied_valued_statement] keeps that premise.
   [last_phase_satisfied_completed_statement] assumes instead a completion
   of [tv] ([valuation_completed]) at the variables that the last phase
   brings in or keeps, in which each name bound by either extension that
   the last phase adds has a value of the type that the extension gives it
   ([env_extension_satisfied]).

   In both, some valuation agrees with the valuation given on the
   variables that the use or the source knows ([extended_from]), strictly
   satisfies the target, and satisfies the definitions that the last phase
   answers at this use ([definitions_hold]). The proofs, in
   FlambdaJoinLastPhaseCompletedProofs.v, use
   [meet_env_add_env_extension_sound] (FlambdaMeetEnvSpec.v).

   The README.md of middle_end/flambda2/rocq/ explains the term valuation. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList OxCamlOption.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaContainerTypesSpec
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
(* A valuation of the target, completed                                     *)
(* ======================================================================== *)

(* [completed] keeps every value of [tv], and at a variable that the use
   or the source knows it has no value where [tv] has none. A value that it
   adds for a variable of [defined] has the kind listed there. *)
Definition valuation_completed (s : Join_env.t) (use : Typing_env.t)
    (defined : list (variable * flambda_kind)) (tv completed : env) : Prop :=
  (∀ (x : variable) (v : value),
     lookup x tv = Some v -> lookup x completed = Some v)
  ∧ (∀ x : variable,
       known_to s use x = true -> lookup x completed = lookup x tv)
  ∧ (∀ (x : variable) (k : flambda_kind) (v : value),
       (x, k) ∈ defined ->
       lookup x tv = None ->
       lookup x completed = Some v ->
       kind_of_value v = k).

(* ======================================================================== *)
(* The last phase, at a completed valuation                                 *)
(* ======================================================================== *)

(* The theorem assumes a completion [tv'] of [tv] at which both
   extensions hold. No statement gives such a completion for the uses of a
   join in the compiler. *)
Definition last_phase_satisfied_completed_statement : Prop :=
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
    (* CR-someday mshinwell: This premise leaves out the runs at which no
       completion of [tv] makes both extensions hold. *)
    (* CR-someday mshinwell: The last phase has no statement here under
       [meet_env_where_valued_sound] (FlambdaMeetWhereValuedSpec.v) with
       values for variables known to the use or source and for names in the
       relation equations. *)
    (∃ tv' : env,
       valuation_completed s use defined tv tv'
       ∧ env_extension_satisfied statics tv' (Env_extension equations)
       ∧ env_extension_satisfied statics tv'
           (Env_extension relation_equations)) ->
    ∃ valuation' : env,
      extended_from use valuation valuation'
      ∧ typing_env_satisfied_strictly statics valuation'
          (Meet_env.typing_env target)
      ∧ extended_from source valuation valuation'
      ∧ definitions_hold definitions index valuation valuation'.

(* ======================================================================== *)
(* The case where every name of an equation added has a value              *)
(* ======================================================================== *)

(* The case where [tv] itself serves: every name of an added equation
   has a value in [tv]. *)
Definition last_phase_satisfied_valued_statement : Prop :=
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
    (* CR-someday mshinwell: This premise leaves out the runs at which a
       name of an equation that the last phase adds has no value in [tv]. *)
    (∀ (n : name) (ty : flambda_type),
       (n, ty) ∈ equations ++ relation_equations ->
       ∃ v : value, value_of_name tv n = Some v) ->
    ∃ valuation' : env,
      extended_from use valuation valuation'
      ∧ typing_env_satisfied_strictly statics valuation'
          (Meet_env.typing_env target)
      ∧ extended_from source valuation valuation'
      ∧ definitions_hold definitions index valuation valuation'.
