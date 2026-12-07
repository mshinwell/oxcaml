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

(* The join at a use that knows every variable that the join brings in.

   This file is to be reviewed: the definitions and the statements.
   The proofs are in FlambdaJoinBroughtInProofs.v, which needs no
   review.

   FlambdaJoinInTermsSpec.v states the sixth part of the contract of
   the join ([join_admits_use], FlambdaJoinSpec.v): for a valuation
   that strictly satisfies a use and the source, there is one that
   strictly satisfies the target and agrees with the first on variables
   known to the use or the source. It states it for the runs of
   [run_with_values] at a use that is not bottom and passes
   [kept_defined_at], on inputs in which every use knows the variables
   that the source knows and no other ([uses_know_the_source]). This
   file states the same with two premises at the use in its place: the
   use knows every variable that the source knows
   ([use_knows_the_source]) and every variable that the join brings in
   ([brought_in_known_at]), that is, one that the target and some use
   that is not bottom know and the source does not.

   The join is [model_join_with] (FlambdaJoinMeetSpec.v), with any test
   for recovering relations and a given meet of expanded types that the
   three statements of the join assume has the two contracts of a meet
   ([meet_expanded_head_keeps], [meet_expanded_head_sound]). At depth 5
   and the fuel of the examples, the model's meet does not have the
   second, with the repaired choices or the compiler's
   ([model_meet_not_sound_statement], FlambdaJoinMeetTagRangeSpec.v;
   [model_meet_not_sound_in_range_statement],
   FlambdaJoinMeetCarriedSpec.v).

   The other statement is [uses_know_the_source_gives_statement].
   Nothing is assumed beyond the premises of each statement. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList OxCamlOption.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaContainerTypesSpec
  FlambdaSemanticsSpec FlambdaClosuresSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaBindingTime FlambdaTypingEnv
  FlambdaTypingEnvSpec FlambdaTypingEnvInvariantSpec
  FlambdaTypingEnvKindedSpec FlambdaJoinEnv FlambdaJoinSpec
  FlambdaJoinEnvSpec FlambdaMeetGrammar FlambdaMeetEnv FlambdaMeet
  FlambdaMeetSpec FlambdaJoinMeet FlambdaJoinMeetSpec
  FlambdaJoinMeetFitsSpec FlambdaJoinInTermsSpec.
Import ListNotations.

(* ======================================================================== *)
(* The two premises                                                         *)
(* ======================================================================== *)

(* The use knows every variable that the source knows. *)
(* CR-someday mshinwell: The statements that take this premise leave out
   a use that does not know every variable that the source knows. *)
Definition use_knows_the_source {A : Type} (inputs : join_inputs A)
    (use : Typing_env.t) : Prop :=
  ∀ x : variable, knows (source inputs) x -> knows use x.

(* Every variable that the join has brought in is known to the use: a
   variable that the target knows, that the source does not know, and
   that some use that is not bottom knows. *)
(* CR-someday mshinwell: The statements that take this premise leave out
   a use that does not know every variable that the join brings in. *)
(* CR-someday mshinwell: [brought_in_known_at]: no example here has
   [model_join] (FlambdaJoinMeet.v) bring in the field variable of a block at
   one use, unknown to another use where the parameter is an immediate. *)
Definition brought_in_known_at {A : Type} (inputs : join_inputs A)
    (target use : Typing_env.t) : Prop :=
  ∀ x : variable,
    knows target x ->
    ~ knows (source inputs) x ->
    (∃ (index0 : Index.t) (use0 : Typing_env.t),
       use_at inputs index0 use0
       ∧ Typing_env.is_bottom use0 = false
       ∧ knows use0 x) ->
    knows use x.

(* Inputs in which every use knows the variables that the source
   knows, and no other, have the two premises at every use, whatever
   the target. *)
Definition uses_know_the_source_gives_statement : Prop :=
  ∀ (A : Type) (inputs : join_inputs A) (target : Typing_env.t)
    (index : Index.t) (use : Typing_env.t),
    uses_know_the_source inputs ->
    use_at inputs index use ->
    use_knows_the_source inputs use
    ∧ brought_in_known_at inputs target use.

(* ======================================================================== *)
(* The sixth part                                                           *)
(* ======================================================================== *)

(* This is [model_join_with_admits_use_valued_statement] with the two
   premises in the place of [uses_know_the_source]; its valuation of
   the target also gives a value to every variable that the use knows. *)
Definition join_with_admits_brought_in_statement : Prop :=
  ∀ (A : Type) (join_choices : Join_env.choices) (join_depth : nat)
    (fuel : fuels) (mh : meet_expanded_head) (avoid : list variable)
    (inputs : join_inputs A) (target : Typing_env.t)
    (analysis : Analysis.t A) (index : Index.t) (use : Typing_env.t)
    (statics : static_env) (valuation : env),
    meet_expanded_head_keeps mh ->
    meet_expanded_head_sound mh ->
    join_inputs_well_formed typing_env_invariant avoid inputs ->
    uses_kinded inputs ->
    uses_agree_with_source_on_kinds inputs ->
    typing_env_fits (source inputs) ->
    uses_fit_otherwise inputs ->
    model_join_with join_choices join_depth fuel mh avoid inputs
    = Some (target, analysis) ->
    use_at inputs index use ->
    Typing_env.is_bottom use = false ->
    use_knows_the_source inputs use ->
    brought_in_known_at inputs target use ->
    kept_defined_at inputs analysis index ->
    typing_env_satisfied_strictly statics valuation use ->
    typing_env_satisfied_strictly statics valuation (source inputs) ->
    run_with_values use statics valuation ->
    ∃ valuation' : env,
      typing_env_satisfied_strictly statics valuation' target
      ∧ agrees_on_known use valuation valuation'
      ∧ agrees_on_known (source inputs) valuation valuation'
      ∧ definitions_hold (Analysis.definitions_in_joined_envs analysis) index
          valuation valuation'
      ∧ definitions_hold
          (Analysis.canonical_definitions_at_normal_mode analysis) index
          valuation valuation'
      ∧ ∀ x : variable,
          knows (source inputs) x
          ∨ knows use x
          ∨ is_bound x (Analysis.definitions_in_joined_envs analysis) = true
          ->
          ∃ v : value, lookup x valuation' = Some v.

(* For a run of [run_with_values], the target valuation strictly satisfies
   the target and agrees with the given valuation on variables known to
   the use or the source, as [join_admits_use_on] requires. *)
Definition join_with_admits_brought_in_on_statement : Prop :=
  ∀ (A : Type) (join_choices : Join_env.choices) (join_depth : nat)
    (fuel : fuels) (mh : meet_expanded_head) (avoid : list variable)
    (inputs : join_inputs A) (target : Typing_env.t)
    (analysis : Analysis.t A) (index : Index.t) (use : Typing_env.t),
    meet_expanded_head_keeps mh ->
    meet_expanded_head_sound mh ->
    join_inputs_well_formed typing_env_invariant avoid inputs ->
    uses_kinded inputs ->
    uses_agree_with_source_on_kinds inputs ->
    typing_env_fits (source inputs) ->
    uses_fit_otherwise inputs ->
    model_join_with join_choices join_depth fuel mh avoid inputs
    = Some (target, analysis) ->
    use_at inputs index use ->
    Typing_env.is_bottom use = false ->
    use_knows_the_source inputs use ->
    brought_in_known_at inputs target use ->
    kept_defined_at inputs analysis index ->
    join_admits_use_on (run_with_values use) (source inputs) use target
      (Analysis.definitions_in_joined_envs analysis)
      (Analysis.canonical_definitions_at_normal_mode analysis) index.

(* In the machine: this is [model_join_with_in_machine_statement] with
   the two premises in the place of [uses_know_the_source]. *)
Definition join_with_brought_in_machine_statement : Prop :=
  ∀ (A : Type) (join_choices : Join_env.choices) (join_depth : nat)
    (fuel : fuels) (mh : meet_expanded_head) (avoid : list variable)
    (inputs : join_inputs A) (target : Typing_env.t)
    (analysis : Analysis.t A) (index : Index.t) (use : Typing_env.t)
    (statics : static_env) (vars valuation : env),
    meet_expanded_head_keeps mh ->
    meet_expanded_head_sound mh ->
    join_inputs_well_formed typing_env_invariant avoid inputs ->
    uses_kinded inputs ->
    uses_agree_with_source_on_kinds inputs ->
    typing_env_fits (source inputs) ->
    uses_fit_otherwise inputs ->
    terms_in_scope_at_uses inputs ->
    model_join_with join_choices join_depth fuel mh avoid inputs
    = Some (target, analysis) ->
    use_at inputs index use ->
    Typing_env.is_bottom use = false ->
    use_knows_the_source inputs use ->
    brought_in_known_at inputs target use ->
    kept_defined_at inputs analysis index ->
    bound_in_terms use vars ->
    typing_env_satisfied_strictly statics valuation use ->
    typing_env_satisfied_strictly statics valuation (source inputs) ->
    agrees_in_terms use valuation vars ->
    run_with_values use statics valuation ->
    bound_in_terms target vars
    ∧ ∃ valuation' : env,
        typing_env_satisfied_strictly statics valuation' target
        ∧ agrees_in_terms target valuation' vars
        ∧ agrees_on_known use valuation valuation'
        ∧ ∀ x : variable,
            knows (source inputs) x
            ∨ knows use x
            ∨ is_bound x (Analysis.definitions_in_joined_envs analysis)
              = true
            ->
            ∃ v : value, lookup x valuation' = Some v.
