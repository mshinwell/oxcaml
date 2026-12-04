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

(* The join that Simplify calls, at a use that knows the variables
   that the join brings in.

   This file is to be reviewed: the definitions and the statements.
   The proofs are in FlambdaJoinBroughtInProofs.v, which needs no
   review.

   What it is for. FlambdaJoinInTermsSpec.v states the sixth part of
   the contract of the join ([join_admits_use], FlambdaJoinSpec.v), at
   one use, for the runs with values, of inputs in which a use knows
   the variables that the source knows AND NO OTHER
   ([uses_know_the_source]). So it says nothing of a join that brings
   a variable in: a variable that uses know and that the source does
   not know, which the join puts in the target under its own name
   (the first case of [join_introduces], FlambdaJoinSpec.v). This
   file states the same with that premise made weaker, and at the one
   use only.

   The two premises in its place.
   - The use knows every variable that the source knows
     ([use_knows_the_source]). Nothing is asked of the other uses,
     and the use may know other variables.
   - Every variable that the join has brought in is known to the use
     ([brought_in_known_at]): a variable that the target knows, that
     the source does not know, and that some use that is not bottom
     knows, is known to this use. It is a premise about the inputs
     and the answer.
   The premise of FlambdaJoinInTermsSpec.v gives both, at every use
   ([uses_know_the_source_gives_statement]).

   The join. It is the one of FlambdaJoinInTermsSpec.v: the
   transcribed join with a meet of expanded types that is given
   ([model_join_with], FlambdaJoinMeetSpec.v), which is supposed to
   have the two contracts of a meet, and with any test for recovering
   relations. It is not [model_join]: THE MODEL'S OWN MEET DOES NOT HAVE
   THE SECOND CONTRACT, with the repaired choices or with the
   compiler's, at the depth and the fuel of two files of examples
   ([model_meet_not_sound_statement], FlambdaJoinMeetTagRangeSpec.v,
   at a tag out of range; [model_meet_not_sound_in_range_statement],
   FlambdaJoinMeetCarriedSpec.v, with tags in range).

   The statements. Each is a statement of FlambdaJoinInTermsSpec.v
   with the two premises in the place of [uses_know_the_source];
   every other premise is the same (the test on the answer
   [kept_defined_at] and the run [run_with_values] are those of that
   file).
   - The sixth part ([join_with_admits_brought_in_statement], after
     [model_join_with_admits_use_valued_statement]):
     a valuation that satisfies the use and the source extends to one
     that satisfies the target, as [join_admits_use] says; and that
     one gives a value to every variable that the source knows, to
     every variable that the use knows, and to every variable that
     the analysis has a definition for.
   - The same as [join_admits_use_on]
     ([join_with_admits_brought_in_on_statement], after
     [model_join_with_admits_use_on_statement]).
   - The same in the machine
     ([join_with_brought_in_machine_statement], after
     [model_join_with_in_machine_statement]).

   Where the second premise holds, and where it does not.
   - Where every use that is not bottom knows every variable that the
     join brings in, it holds at every use that is not bottom.
   - Where some uses know such a variable and others do not, it
     holds at a use that knows every such variable, and FAILS at a
     use that does not know one of them. Nothing is stated here of a
     use at which it fails. An instance, by a computation of the
     model's own join that is in no file of the tree (it is not a
     theorem, and the join of the statements of this file is
     another, with a meet that is given): a parameter is an
     immediate at one use and, at the other, a block whose field is
     a variable of that use; the join brings that variable in, and
     the first use does not know it.

   REACH (the tester's count of 28 November 2026, made in the
   compiler and not in the model: the compiler's Simplify with the
   n-way join, which is not its default, on the 1021 .fl test units
   of the tree; each join of the uses of a continuation that Simplify
   makes, at each environment given to it that is not bottom). THE
   COUNT IS OF THREE TESTS OF THE TESTER'S CHECKER, P1, P2 AND P3,
   which stand for the two premises of this file and for
   [kept_defined_at]. THEY ARE NOT THOSE PREMISES.
   - In the three, "knows" is membership with no minimal name mode,
     and the variables of an environment that a test lists are those
     that its levels define, after the initial scope.
   - P1 lists the variables of the source so, and asks of each one
     that the source knows whether the use knows it. A variable that
     the listing leaves out is not asked (a name of another
     compilation unit is such a one). The premise
     [use_knows_the_source] is of every variable that the source
     knows.
   - P2 lists the variables of the join's result so, takes those
     that the result knows, that the source does not know and that
     some use that is not bottom knows, and asks whether the use
     knows each of them.
   - P3 is of the variables that the join makes and keeps. It says
     "holds" at every use of a join if each such variable has a
     [Simple] at every environment joined. Where one has not, the
     count does not say at which environments, and P3 says "not
     decided" at each use of the join: that is not a failure of
     [kept_defined_at] at the use.
   The figures.
   - At the default level: 2516 joins, each with one use that is not
     bottom. P1, P2 and P3 say "holds" at each of the 2516 uses.
   - At -O3: 3720 uses that are not bottom. P1 says "holds" at each
     of them. P2 says "holds" at 3673 and "fails" at 47, which are
     uses of 41 joins; each of the 41 brings in at least one
     variable. P3 says "holds" at 3714 and "not decided" at 6. The
     three say "holds" together at 3670 uses, and at every use that
     is not bottom in 3091 joins.
   These are what the checker saw. They do not prove that the
   premises of the statements hold in those runs of the compiler.
   The other premises are not counted: the two contracts of the meet
   that is given, what is asked of the inputs, and what is asked of
   the valuation.

   What this does not cover.
   - The model's own join ([model_join]): see above.
   - A use that does not know a variable brought in. The valuation
     of the target that the proof makes takes the values of the
     variables that the use or the source knows, and the theorem
     under it asks a value for each name of an equation that the join
     adds; a variable brought in that the use does not know has none
     there.
   - That every variable that the target knows has a value: a meet
     that is given may define a variable, of which nothing is said.
   - What FlambdaJoinInTermsSpec.v does not cover, for the rest: a
     run in which a variable that the use knows has no value; the
     range of the valuation; a use that is bottom.

   Nothing is assumed beyond the premises of each statement. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList OxCamlOption.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaMapSpec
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
Definition use_knows_the_source {A : Type} (inputs : join_inputs A)
    (use : Typing_env.t) : Prop :=
  ∀ x : variable, knows (source inputs) x -> knows use x.

(* A variable that the join has brought into the target under its
   own name is known to the use: a variable that the target knows,
   that the source does not know, and that some use that is not
   bottom knows. *)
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

(* Inputs in which a use knows the variables that the source knows,
   and no other, have the two premises at every use, whatever the
   target. *)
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

(* [model_join_with_admits_use_valued_statement]
   (FlambdaJoinInTermsSpec.v) with the two premises at the use in the
   place of [uses_know_the_source]; and the valuation of the target
   gives a value also to every variable that the use knows. *)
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

(* The same as the predicate of the contract, for those runs. *)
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

(* In the machine: [model_join_with_in_machine_statement]
   (FlambdaJoinInTermsSpec.v) with the two premises at the use in the
   place of [uses_know_the_source]. *)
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
