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

(* THE CONTRACT ON RUNS OF THE TRANSCRIBED JOIN, FOR USES THAT KNOW
   MORE THAN THE SOURCE, WHERE THE JOIN ADDS EQUATIONS ONLY ON NAMES
   THAT HAVE VALUES.

   THIS FILE NAMES THE MODEL ONLY, and no file of Simplify in Rocq. It
   continues FlambdaModelJoinOnRunsSpec.v.

   WHICH JOIN: the transcribed join, the model's text of the compiler's
   n-way join, with a meet of expanded types that is given and has its
   two contracts. Not the binary join.

   THE MEET IS ASSUMED. The theorems take the meet of expanded types
   that the join calls as given, with its two contracts
   ([meet_expanded_head_keeps], [meet_expanded_head_sound]). The model's
   own text of the compiler's meet (the compiler's choices, join depth
   5, fuel 20 of each kind) does not have the second
   ([model_meet_not_sound_in_range_statement],
   FlambdaJoinMeetCarriedSpec.v 373 to 375), so at that meet the premise
   is false and the theorems say nothing of its calls; that does not
   refute them. It is not shown that a compiler term can give the meet
   the counterexample's inputs and valuation.

   WHAT IT ADDS TO [model_join_with_guarantees_on_statement]
   (FlambdaModelJoinOnRunsSpec.v). That statement asks that each use
   know the variables of the source AND NO OTHER
   ([uses_know_the_source], FlambdaJoinInTermsSpec.v) and that the
   answer pass the test [kept_defined_at_uses_b]. This one asks
   neither. In their place it asks one direction of the first
   ([uses_know_at_least_the_source]: each use knows every variable
   that the source knows), and TWO NAMED PREMISES ON THE RUN OF THE
   JOIN, at each use that is not bottom and for each valuation that
   satisfies the use and the source strictly and has the property
   [run_with_values] (FlambdaJoinInTermsSpec.v):
   - [join_relations_valued]: [relation_scrutinees_have_values]
     (FlambdaJoinDefineSpec.v) of the relations that the join keeps:
     where the variable that holds the result of a relation kept has a
     value in the valuation of the target ([target_valuation],
     FlambdaJoinStateSpec.v), the variable that the relation is on has
     one;
   - [join_adds_on_valued_names]: every name of an equation that the
     last phase adds has a value in the valuation of the target.
   The other premises are those of
   [model_join_with_guarantees_on_statement], the same words. The
   conclusion is the same: [join_guarantees_on] of [run_with_values].

   WHAT IS NOT COVERED. A use at which the join adds an equation on a
   name that has no value in the valuation of the target: a variable
   brought in from other uses that this use does not know, or a
   variable made at the join that has no definition at this use. A
   count outside this tree, on the four n-way sets (the tests and
   the standard library, at the default level and at -O3), read the
   compiler's states, not runs: the uses that fail its static check of
   [join_adds_on_valued_names] (a name of an equation added that the
   use does not know and that has no definition at it) are 0, 46, 518
   and 700 of 2516, 3720, 44350 and 49812 uses that are not bottom; its
   static check of [join_relations_valued] fails at none of 0, 161,
   1789 and 2347 relations kept with their uses. THESE ARE COUNTS OF A
   STATIC CHECK, NOT COUNTS OF PREMISES REFUTED OR SHOWN ON RUNS, AND
   NOT A PROOF that the premises hold on any run: the premises are of
   every valuation, and the agreement of the compiler's call with the
   transcribed join is not shown here. "Has a value" in that count is
   read so: the use knows the variable, or the source knows it, or the
   join defines it at the use; not a value on every run. The same
   static check of [join_relations_valued] fails at none of the
   programs kept for discrepancy T5-10, a demonstrated fault of the
   n-way join of the compiler that this tree follows (fixed in main;
   the change is not in this tree: FlambdaModelJoinOnRunsSpec.v): it
   does not see that fault. A count outside this tree, a static
   reading: in the four sets, the calls with a use that knows both a
   variable that an earlier join left without a value at one of its uses
   and a parameter of the handler of a join that left it so (the count's
   test of scope, which is of environments: it does not show that a run
   reaches the use through such a join) are 0, 51, 4167 and 4541 of
   2516, 3133, 38454 and 42716. The theorem's admission guarantee is of the
   valuations in which every variable that the use knows has a value
   ([run_with_values]; [knows] does not look at the name mode, so a
   variable that exists only in types counts): a valuation that gives
   such a variable no value is outside the guarantee, and is not a
   counterexample to it. The count does not show that a run at such a
   use is outside it: a valuation may give a value to a variable that
   exists only in types, and the count shows neither that the path is
   taken nor that no such value can be given. The comment introducing
   [Recovered] in FlambdaJoinMeetExamplesSpec.v describes a path through
   the second use of [k0] and the first of [k2] on which [x] has no
   value. The statements there compute the join's answers; they prove
   nothing of runs. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList OxCamlOption.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaMapSpec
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

(* A PREMISE ON THE RUN OF THE JOIN: at each use that is not bottom,
   for each valuation that satisfies the use and the source strictly
   and has [run_with_values], [P] holds of the state, the relations
   kept and the equations of the last phase of the run
   ([model_join_run], FlambdaJoinMeetSpec.v). *)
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

(* The relations kept: [relation_scrutinees_have_values]. *)
Definition join_relations_valued {A : Type}
    (join_choices : Join_env.choices) (join_depth : nat) (fuel : fuels)
    (avoid : list variable) (inputs : join_inputs A) : Prop :=
  on_the_runs_of_the_join join_choices join_depth fuel avoid inputs
    (fun s3 relations3 _ index use valuation =>
       relation_scrutinees_have_values s3 relations3 index use valuation).

(* The equations of the last phase are on names that have values in the
   valuation of the target. *)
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

(* [model_join_with_guarantees_on_statement] (FlambdaModelJoinOnRunsSpec.v)
   with [uses_know_at_least_the_source], [join_relations_valued] and
   [join_adds_on_valued_names] in the place of [uses_know_the_source]
   and of the test [kept_defined_at_uses_b]. *)
Definition model_join_with_guarantees_on_valued_statement : Prop :=
  ∀ (A : Type) (join_choices : Join_env.choices) (join_depth : nat)
    (fuel : fuels) (mh : meet_expanded_head) (avoid : list variable)
    (inputs : join_inputs A) (target : Typing_env.t)
    (analysis : Analysis.t A),
    meet_expanded_head_keeps mh ->
    meet_expanded_head_sound mh ->
    join_inputs_well_formed typing_env_invariant avoid inputs ->
    uses_kinded inputs ->
    uses_agree_with_source_on_kinds inputs ->
    typing_env_fits (source inputs) ->
    uses_fit_otherwise inputs ->
    uses_know_at_least_the_source inputs ->
    join_relations_valued join_choices join_depth fuel avoid inputs ->
    join_adds_on_valued_names join_choices join_depth fuel avoid inputs ->
    model_join_with join_choices join_depth fuel mh avoid inputs
    = Some (target, analysis) ->
    join_guarantees_on
      (fun (_ : Index.t) (use : Typing_env.t) => run_with_values use)
      typing_env_invariant avoid inputs target analysis.
