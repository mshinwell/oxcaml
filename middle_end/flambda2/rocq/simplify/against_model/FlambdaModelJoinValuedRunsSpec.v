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

(* This file states [model_join_with_guarantees_on_valued_statement], about
   the transcribed join: the model's text of the compiler's n-way join of
   typing environments, with a meet of expanded types [mh] that is given
   ([model_join_with], FlambdaJoinMeetSpec.v). [model_join], the join that
   Simplify calls, is this join at the model's own meet. README.md explains
   the term model.

   If the join returns a target and an analysis, the statement gives
   [join_guarantees_on] (FlambdaModelJoinOnRunsSpec.v). For admission at a
   use it assumes [run_with_values] (FlambdaJoinInTermsSpec.v): the static
   environment is valid, the valuation gives every variable the use knows a
   value, and each block obtained from a simple whose free variables the use
   knows has a tag in range. A typing environment knows a variable when it
   binds it, whatever its name mode.

   The statement assumes that [mh] has [meet_expanded_head_keeps] and
   [meet_expanded_head_sound], and the other premises of
   [model_join_with_guarantees_on_statement] (FlambdaModelJoinOnRunsSpec.v)
   except two: that each use knows the variables of the source and no other
   ([uses_know_the_source]), and that the answer passes the test
   [kept_defined_at_uses_b]. In their place it assumes that each use knows
   every variable that the source knows, and two premises on the run of the
   join: [join_relations_valued] on the relations that it keeps, and
   [join_adds_on_valued_names] on the equations that its last phase adds. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList OxCamlOption.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaContainerTypesSpec
  FlambdaSemanticsSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaTypingEnv FlambdaTypingEnvSpec
  FlambdaTypingEnvInvariantSpec FlambdaJoinEnv FlambdaJoinSpec
  FlambdaJoinStateSpec FlambdaJoinDefineSpec FlambdaMeetEnv FlambdaMeetSpec
  FlambdaJoinMeet FlambdaJoinMeetSpec FlambdaJoinMeetFitsSpec
  FlambdaJoinInTermsSpec.
From SimplifyAgainstModel Require Import FlambdaModelJoinOnRunsSpec.
Import ListNotations.

(* Each use knows every variable that the source knows: one direction
   of [uses_know_the_source] (FlambdaJoinInTermsSpec.v). *)
Definition uses_know_at_least_the_source {A : Type} (inputs : join_inputs A)
    : Prop :=
  ∀ (index : Index.t) (use : Typing_env.t) (x : variable),
    use_at inputs index use -> knows (source inputs) x -> knows use x.

(* [P] holds at every run of the join ([model_join_run],
   FlambdaJoinMeetSpec.v), at each use that is not bottom, for each valuation
   that satisfies the use and the source strictly and has [run_with_values]. *)
Definition on_the_runs_of_the_join {A : Type}
    (join_choices : Join_env.choices) (join_depth : nat) (fuel : fuels)
    (avoid : list variable) (inputs : join_inputs A)
    (P : Join_env.t -> Join_env.inverse_relations ->
         list (name * flambda_type) -> Index.t -> Typing_env.t -> env ->
         Prop) : Prop :=
  ∀ (envs : Joined_envs.t) (s3 : Join_env.t)
    (relations3 : Join_env.inverse_relations)
    (kept : list (variable * flambda_kind))
    (equations relation_equations : list (name * flambda_type))
    (definitions : finite_map (Simples_in_joined_envs.t * flambda_kind))
    (index : Index.t) (use : Typing_env.t) (statics : static_env)
    (valuation : env),
    model_join_run join_choices join_depth fuel avoid inputs envs s3
      relations3 kept equations relation_equations definitions ->
    use_at inputs index use ->
    Typing_env.is_bottom use = false ->
    typing_env_satisfied_strictly statics valuation use ->
    typing_env_satisfied_strictly statics valuation (source inputs) ->
    run_with_values use statics valuation ->
    P s3 relations3 (equations ++ relation_equations) index use valuation.

(* The relations that the join keeps have [relation_scrutinees_have_values]
   (FlambdaJoinDefineSpec.v): where the variable that holds a relation's
   result has a value in the valuation of the target ([target_valuation],
   FlambdaJoinStateSpec.v), the variable that the relation is on has one. *)
Definition join_relations_valued {A : Type}
    (join_choices : Join_env.choices) (join_depth : nat) (fuel : fuels)
    (avoid : list variable) (inputs : join_inputs A) : Prop :=
  on_the_runs_of_the_join join_choices join_depth fuel avoid inputs
    (fun s3 relations3 _ index use valuation =>
       relation_scrutinees_have_values s3 relations3 index use valuation).

(* For each use and valuation in [on_the_runs_of_the_join], this premise
   requires every equation added in the last phase to be on a name with a
   value in the target valuation. *)
(* CR-someday mshinwell: One failure at such a use and valuation excludes
   the whole join. The name may be a variable from another use that this
   use does not know, or one the join creates without a definition at this
   use. *)
Definition join_adds_on_valued_names {A : Type}
    (join_choices : Join_env.choices) (join_depth : nat) (fuel : fuels)
    (avoid : list variable) (inputs : join_inputs A) : Prop :=
  on_the_runs_of_the_join join_choices join_depth fuel avoid inputs
    (fun s3 _ added index use valuation =>
       ∀ (n : name) (ty : flambda_type),
         (n, ty) ∈ added ->
         ∃ v : value,
           value_of_name (target_valuation s3 index use valuation) n
           = Some v).

(* The statement is [model_join_with_guarantees_on_statement]
   (FlambdaModelJoinOnRunsSpec.v) with [uses_know_at_least_the_source],
   [join_relations_valued] and [join_adds_on_valued_names] in place of
   [uses_know_the_source] and of the test [kept_defined_at_uses_b]. *)
Definition model_join_with_guarantees_on_valued_statement : Prop :=
  ∀ (A : Type) (join_choices : Join_env.choices) (join_depth : nat)
    (fuel : fuels) (mh : meet_expanded_head) (avoid : list variable)
    (inputs : join_inputs A) (target : Typing_env.t)
    (analysis : Analysis.t A),
    meet_expanded_head_keeps mh ->
    (* CR-someday mshinwell: At the compiler's choices, join depth 5 and fuel
       20 of each kind, the model's own meet fails this premise
       ([model_meet_not_sound_in_range_statement],
       FlambdaJoinMeetCarriedSpec.v), so this statement is not about
       [model_join] at those settings. *)
    meet_expanded_head_sound mh ->
    join_inputs_well_formed typing_env_invariant avoid inputs ->
    uses_kinded inputs ->
    uses_agree_with_source_on_kinds inputs ->
    typing_env_fits (source inputs) ->
    uses_fit_otherwise inputs ->
    uses_know_at_least_the_source inputs ->
    join_relations_valued join_choices join_depth fuel avoid inputs ->
    (* CR-someday mshinwell: [join_adds_on_valued_names] is not replaced, in
       any statement of the join's contract, by [unvalued_assigned]
       (FlambdaJoinLastPhaseAssignedSpec.v): that the unvalued names of the
       added equations can be given values of their own types. *)
    join_adds_on_valued_names join_choices join_depth fuel avoid inputs ->
    model_join_with join_choices join_depth fuel mh avoid inputs
    = Some (target, analysis) ->
    join_guarantees_on
      (fun (_ : Index.t) (use : Typing_env.t) => run_with_values use)
      typing_env_invariant avoid inputs target analysis.
