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

(* The sixth part of the contract of the join, stated of the model's own join.

   This file is to be reviewed: the definitions and the statements.
   The proofs are in FlambdaJoinOwnProofs.v, which needs no review.

   The sixth part is [join_admits_use] (FlambdaJoinSpec.v), here at one use
   and for the runs with values ([run_with_values], FlambdaJoinInTermsSpec.v).
   The contract [meet_expanded_head_sound_on] at [run_admitted]
   (FlambdaJoinMeetCheckedSpec.v) is [meet_expanded_head_sound] with
   [run_admitted] asked both of the input valuation and of a witness valuation
   for the environment the meet returns. The model's own meet has it where the
   meet made with the join that checks (FlambdaJoinMeetChecked.v) answers.

   - [join_on_runs_admits_statement], [join_on_runs_admits_on_statement]:
     two statements of FlambdaJoinBroughtInSpec.v, with that contract.
   - [guarded_meet] answers what [checked_meet] answers, and has the
     contracts of a meet, the second on the runs admitted.
   - The join of the uses answers the same with [guarded_meet] as with
     [checked_meet], since it answers the same with a meet that answers more.
   - Where the join of the uses answers with [guarded_meet], [model_join]
     answers the same; under the premises of [own_join_admits_statement] on
     a use, its target admits that use on the runs with values.

   The meets here, and so the statements about [model_join], use the
   repaired choices of the join and of the meet ([Join_env.repaired_choices],
   [repaired_choices]), which the compiler does not make. The README.md of
   middle_end/flambda2/rocq/ explains the term contract. Nothing is
   assumed beyond the premises of each statement. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList OxCamlOption.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaContainerTypesSpec
  FlambdaSemanticsSpec FlambdaClosuresSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaBindingTime FlambdaTypingEnv
  FlambdaTypingEnvSpec FlambdaTypingEnvInvariantSpec
  FlambdaTypingEnvKindedSpec FlambdaJoinEnv FlambdaJoinSpec
  FlambdaJoinEnvSpec FlambdaMeetGrammar FlambdaExpandHead FlambdaMeetEnv
  FlambdaMeet FlambdaMeetSpec FlambdaMeetTerminationSpec FlambdaMeetRunsSpec
  FlambdaJoinMeet FlambdaJoinMeetSpec FlambdaJoinMeetFitsSpec
  FlambdaJoinInTermsSpec FlambdaJoinBroughtInSpec FlambdaJoinMeetChecked
  FlambdaJoinMeetCheckedSpec FlambdaJoinMeetOwnSpec.
Import ListNotations.

(* ======================================================================== *)
(* The join with a meet that is given, on the runs admitted                 *)
(* ======================================================================== *)

(* [join_with_admits_brought_in_statement] (FlambdaJoinBroughtInSpec.v), with
   [meet_expanded_head_sound_on] at [run_admitted] asked of [mh] where it asks
   [meet_expanded_head_sound]; and it concludes [run_admitted] at the target. *)
Definition join_on_runs_admits_statement : Prop :=
  ∀ (A : Type) (join_choices : Join_env.choices) (join_depth : nat)
    (fuel : fuels) (mh : meet_expanded_head) (avoid : list variable)
    (inputs : join_inputs A) (target : Typing_env.t)
    (analysis : Analysis.t A) (index : Index.t) (use : Typing_env.t)
    (statics : static_env) (valuation : env),
    meet_expanded_head_keeps mh ->
    meet_expanded_head_sound_on run_admitted mh ->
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
      ∧ run_admitted statics valuation' target
      ∧ ∀ x : variable,
          knows (source inputs) x
          ∨ knows use x
          ∨ is_bound x (Analysis.definitions_in_joined_envs analysis) = true
          ->
          ∃ v : value, lookup x valuation' = Some v.

(* [join_with_admits_brought_in_on_statement], with the same premise
   changed: the predicate of the contract, for the runs with values. *)
Definition join_on_runs_admits_on_statement : Prop :=
  ∀ (A : Type) (join_choices : Join_env.choices) (join_depth : nat)
    (fuel : fuels) (mh : meet_expanded_head) (avoid : list variable)
    (inputs : join_inputs A) (target : Typing_env.t)
    (analysis : Analysis.t A) (index : Index.t) (use : Typing_env.t),
    meet_expanded_head_keeps mh ->
    meet_expanded_head_sound_on run_admitted mh ->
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

(* ======================================================================== *)
(* The meets                                                                *)
(* ======================================================================== *)

(* The meet of expanded types made with the join that checks
   (FlambdaJoinMeetChecked.v), with the repaired choices of the join
   and of the meet, at the fuel of the model's meet. *)
Definition checked_meet (join_depth : nat) (fuel : fuels)
    : meet_expanded_head :=
  Meet.meet_expanded_head
    (checked_join_scoped_envs Join_env.repaired_choices join_depth fuel)
    repaired_choices (fuel_of_meet fuel).

(* The model's own meet of expanded types, with the same choices. *)
Definition own_meet (join_depth : nat) (fuel : fuels) : meet_expanded_head :=
  model_meet_expanded_head Join_env.repaired_choices repaired_choices
    join_depth fuel.

(* The model's own meet, asked only where [checked_meet] answers. *)
Definition guarded_meet (join_depth : nat) (fuel : fuels)
    : meet_expanded_head :=
  where_answers (checked_meet join_depth fuel) (own_meet join_depth fuel).

(* The guarded meet answers what [checked_meet] answers. *)
Definition guarded_meet_is_checked_statement : Prop :=
  ∀ (join_depth : nat) (fuel : fuels) (menv : Meet_env.t)
    (expanded1 expanded2 : Expanded_type.t),
    guarded_meet join_depth fuel menv expanded1 expanded2
    = checked_meet join_depth fuel menv expanded1 expanded2.

(* The guarded meet has the first contract of a meet
   ([meet_expanded_head_keeps]), and the second on the runs admitted. *)
Definition guarded_meet_has_contracts_statement : Prop :=
  ∀ (join_depth : nat) (fuel : fuels),
    meet_expanded_head_keeps (guarded_meet join_depth fuel)
    ∧ meet_expanded_head_sound_on run_admitted (guarded_meet join_depth fuel).

(* ======================================================================== *)
(* The join of the uses and a meet that answers more                        *)
(* ======================================================================== *)

(* Wherever the join answers with a meet, it gives the same answer
   with a meet that answers more ([meet_head_le]). *)
Definition join_with_monotone_statement : Prop :=
  ∀ (A : Type) (join_choices : Join_env.choices) (join_depth : nat)
    (fuel : fuels) (mh mh' : meet_expanded_head) (avoid : list variable)
    (inputs : join_inputs A) (result : Typing_env.t * Analysis.t A),
    meet_head_le mh mh' ->
    model_join_with join_choices join_depth fuel mh avoid inputs
    = Some result ->
    model_join_with join_choices join_depth fuel mh' avoid inputs
    = Some result.

(* The join of the uses answers the same with the guarded meet and
   with the meet made with the join that checks. *)
Definition guarded_join_is_checked_join_statement : Prop :=
  ∀ (A : Type) (join_choices : Join_env.choices) (join_depth : nat)
    (fuel : fuels) (avoid : list variable) (inputs : join_inputs A)
    (result : Typing_env.t * Analysis.t A),
    model_join_with join_choices join_depth fuel
      (guarded_meet join_depth fuel) avoid inputs
    = Some result
    <-> model_join_with join_choices join_depth fuel
          (checked_meet join_depth fuel) avoid inputs
        = Some result.

(* ======================================================================== *)
(* The model's own join                                                     *)
(* ======================================================================== *)

(* Where the join of the uses answers with the guarded meet, the model's
   own join answers the same. No statement lists the joins made inside a
   meet and derives the premise from their checks, or gives an input at
   which it holds. *)
Definition own_join_answers_statement : Prop :=
  ∀ (A : Type) (join_depth : nat) (fuel : fuels) (avoid : list variable)
    (inputs : join_inputs A) (target : Typing_env.t)
    (analysis : Analysis.t A),
    (* CR-someday mshinwell: This premise, which the next two statements
       also have, leaves out the joins at which the join of the uses does
       not answer with the guarded meet. That meet answers nothing where a
       join made inside it fails the check [written_passes]
       (FlambdaJoinMeetChecked.v). *)
    model_join_with Join_env.repaired_choices join_depth fuel
      (guarded_meet join_depth fuel) avoid inputs
    = Some (target, analysis) ->
    model_join Join_env.repaired_choices repaired_choices join_depth fuel
      avoid inputs
    = Some (target, analysis).

(* Where the join with the guarded meet answers, [model_join] answers the same,
   and [join_on_runs_admits_statement] holds at a use that is not bottom and
   has [use_knows_the_source], [brought_in_known_at] and [kept_defined_at]. *)
Definition own_join_admits_statement : Prop :=
  ∀ (A : Type) (join_depth : nat) (fuel : fuels) (avoid : list variable)
    (inputs : join_inputs A) (target : Typing_env.t)
    (analysis : Analysis.t A) (index : Index.t) (use : Typing_env.t)
    (statics : static_env) (valuation : env),
    join_inputs_well_formed typing_env_invariant avoid inputs ->
    uses_kinded inputs ->
    uses_agree_with_source_on_kinds inputs ->
    typing_env_fits (source inputs) ->
    uses_fit_otherwise inputs ->
    model_join_with Join_env.repaired_choices join_depth fuel
      (guarded_meet join_depth fuel) avoid inputs
    = Some (target, analysis) ->
    use_at inputs index use ->
    Typing_env.is_bottom use = false ->
    use_knows_the_source inputs use ->
    brought_in_known_at inputs target use ->
    kept_defined_at inputs analysis index ->
    typing_env_satisfied_strictly statics valuation use ->
    typing_env_satisfied_strictly statics valuation (source inputs) ->
    run_with_values use statics valuation ->
    model_join Join_env.repaired_choices repaired_choices join_depth fuel
      avoid inputs
    = Some (target, analysis)
    ∧ ∃ valuation' : env,
        typing_env_satisfied_strictly statics valuation' target
        ∧ agrees_on_known use valuation valuation'
        ∧ agrees_on_known (source inputs) valuation valuation'
        ∧ definitions_hold (Analysis.definitions_in_joined_envs analysis)
            index valuation valuation'
        ∧ definitions_hold
            (Analysis.canonical_definitions_at_normal_mode analysis) index
            valuation valuation'
        ∧ run_admitted statics valuation' target
        ∧ ∀ x : variable,
            knows (source inputs) x
            ∨ knows use x
            ∨ is_bound x (Analysis.definitions_in_joined_envs analysis)
              = true
            ->
            ∃ v : value, lookup x valuation' = Some v.

(* The same, as the predicate of the contract for the runs with
   values. *)
Definition own_join_admits_on_statement : Prop :=
  ∀ (A : Type) (join_depth : nat) (fuel : fuels) (avoid : list variable)
    (inputs : join_inputs A) (target : Typing_env.t)
    (analysis : Analysis.t A) (index : Index.t) (use : Typing_env.t),
    join_inputs_well_formed typing_env_invariant avoid inputs ->
    uses_kinded inputs ->
    uses_agree_with_source_on_kinds inputs ->
    typing_env_fits (source inputs) ->
    uses_fit_otherwise inputs ->
    model_join_with Join_env.repaired_choices join_depth fuel
      (guarded_meet join_depth fuel) avoid inputs
    = Some (target, analysis) ->
    use_at inputs index use ->
    Typing_env.is_bottom use = false ->
    use_knows_the_source inputs use ->
    brought_in_known_at inputs target use ->
    kept_defined_at inputs analysis index ->
    model_join Join_env.repaired_choices repaired_choices join_depth fuel
      avoid inputs
    = Some (target, analysis)
    ∧ join_admits_use_on (run_with_values use) (source inputs) use target
        (Analysis.definitions_in_joined_envs analysis)
        (Analysis.canonical_definitions_at_normal_mode analysis) index.
