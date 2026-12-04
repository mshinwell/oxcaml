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

(* The model's own join of the uses of a continuation, where the check
   of the meet passes.

   This file is to be reviewed: the definitions and the statements.
   The proofs are in FlambdaJoinOwnProofs.v, which needs no review.

   READ THIS FIRST.
   - THE CONTRACT THAT THE MODEL STATES FOR ITS JOIN,
     [sound_join_where_values_are_read] (FlambdaJoinSpec.v), STAYS NOT
     PROVED. What is here is of ONE part of it, the sixth
     ([join_admits_use]); for the runs with values
     ([run_with_values], FlambdaJoinInTermsSpec.v), which are not the
     runs of that contract; and of fewer inputs.
   - THE LAST THREE STATEMENTS, ABOUT THE MODEL'S OWN JOIN, ARE OF THE
     MODEL'S JOIN WITH FOUR REPAIRS THAT THE COMPILER HAS NOT, AND NOT
     OF THE JOIN THAT THE COMPILER RUNS: they use the repaired choices
     of the join and of the meet, and so do the three meets defined
     here. One repair is in the join
     ([Join_env.repaired_choices], FlambdaJoinEnv.v: a
     relation is recovered on a variable only if, besides the
     compiler's test, the variable stands in every environment joined
     for a [Simple] that has an alias that may occur in terms). Three
     are in the meet ([repaired_choices], FlambdaMeet.v: the name of
     which a number among some tags is [Get_tag] gets a type that
     allows an immediate; a variable that the environment knows is
     not defined again; where [meet_row_like] keeps one case only,
     the variables that the environment of that case defines are
     defined in the result). A run of the compiler with the n-way
     join makes none of the four. Those three statements give no
     theorem of the model's own join with the compiler's choices.
     The statements before them, about a meet that is given and
     about the answer of the join with a meet that answers more, are
     of any test for recovering relations in the join of the uses;
     none of them is of the compiler's own meet. Nothing here is of
     the compiler's default path, the binary join. The four repairs
     are described from the model's definitions that are named, and
     the files of the model's functions say where else those are not
     the compiler's; nothing is added to that here.
   - WHERE THE PREMISE ON THE MEETS FAILS AT A JOIN, THE STATEMENTS
     ABOUT THE MODEL'S OWN JOIN SAY NOTHING OF THAT JOIN: not that the
     model's join answers, and nothing of what it answers.
   - THE STATEMENTS OF THE SIXTH PART SAY NOTHING AT A USE THAT DOES
     NOT KNOW A VARIABLE THAT THE JOIN BRINGS IN (the premise
     [brought_in_known_at], FlambdaJoinBroughtInSpec.v). That the
     model's own join answers ([own_join_answers_statement]) asks
     nothing of a use.

   What it is for. FlambdaJoinBroughtInSpec.v states the sixth part of
   the contract of the join ([join_admits_use], FlambdaJoinSpec.v), at
   one use, for the join with a meet that is GIVEN and is supposed to
   have the two contracts of a meet on every run. The model's own meet
   does not have the second of them ([model_meet_not_sound_statement],
   FlambdaJoinMeetTagRangeSpec.v;
   [model_meet_not_sound_in_range_statement],
   FlambdaJoinMeetCarriedSpec.v). It has it on the runs admitted
   ([run_admitted], FlambdaJoinMeetCheckedSpec.v), where the meet made
   with the join that checks answers
   ([own_meet_sound_where_checked_answers_statement],
   FlambdaJoinMeetOwnSpec.v). This file puts the two together.

   The statements.
   - The join with a meet that is given, the second contract of the
     meet asked ON THE RUNS ADMITTED ONLY
     ([join_on_runs_admits_statement]; and the same as the predicate
     of the contract, [join_on_runs_admits_on_statement]). They are
     the first two statements about the sixth part of
     FlambdaJoinBroughtInSpec.v with ONE premise changed:
     [meet_expanded_head_sound_on run_admitted mh]
     (FlambdaMeetRunsSpec.v, FlambdaJoinMeetCheckedSpec.v) where those
     have [meet_expanded_head_sound mh]. The first, which names the
     valuation, also concludes that the run is admitted at the target
     ([run_admitted]): with the valuation that satisfies the target,
     every block that a [Simple] evaluates to has its tag in range
     where the target knows every variable of that [Simple] (so the
     static block of every symbol has: a symbol has no variable), and
     every variable that may occur in terms under the target has a
     value. The second, the predicate of the contract for the runs
     with values, does not have that conclusion. The premise that is
     changed is not just the contract of the meet asked of fewer
     valuations: it also asks that the run is admitted in the
     environment that the meet answers. No implication between the
     two forms of the contract of a meet that is given is stated
     here, in either direction.
   - The meets ([checked_meet], [own_meet], [guarded_meet]). The
     guarded meet is the model's own meet asked only where the meet
     made with the join that checks answers. It answers what that
     meet answers ([guarded_meet_is_checked_statement]). It has the
     first contract of a meet, and the second on the runs admitted
     ([guarded_meet_has_contracts_statement]).
   - The join of the uses answers the same with a meet that answers
     more ([join_with_monotone_statement]). So it answers the same
     with the guarded meet and with the meet made with the join that
     checks ([guarded_join_is_checked_join_statement]).
   - THE MODEL'S OWN JOIN. If the join answers with the guarded meet,
     the model's own join ([model_join], with the repaired choices)
     answers the same target and the same analysis
     ([own_join_answers_statement]). And at a use that is not bottom
     and has the three premises on the use of
     FlambdaJoinBroughtInSpec.v ([use_knows_the_source],
     [brought_in_known_at], [kept_defined_at]), the target admits the
     use on the runs with values ([own_join_admits_statement], which
     names the valuation and also concludes that the run is admitted
     at the target; as the predicate of the contract, without that
     conclusion, [own_join_admits_on_statement]).

   THE PREMISE ON THE MEETS: "the join answers with the guarded
   meet". It is the same as: the join of the uses answers with the
   meet made with the join that checks
   ([guarded_join_is_checked_join_statement]). The join of the uses
   calls the meet that it is given in one place: where it adds its
   equations, and then its relation equations, to the target. The
   join that checks (FlambdaJoinMeetChecked.v) is the model's join
   made to answer nothing where its last phase defines a variable,
   or gives an equation to a name that has no equation in the level
   cut from some environment joined ([written_passes]); a meet that
   called it then answers nothing. That the premise holds wherever
   every join inside those meets passes that check is NOT stated: no
   statement here names the joins that a meet calls.

   What is known of the premise in the model, BY A COMPUTATION THAT
   IS IN NO FILE OF THE TREE AND IS NOT A THEOREM (102 small inputs
   that the writer of this file made, each with two or three uses of
   one parameter; the depth 5 of the join and one fuel). The model's
   own join, the join with the guarded meet and the join with the
   meet made with the join that checks answer at each of the 102.
   With a meet whose join always answers nothing, the join of the
   uses still answers at 72 of them, and answers nothing at the 30
   others (in each of those, one use has a block of tag 1 for the
   parameter and another a block of tag 0). THAT COMPARES WHAT IS
   ANSWERED: it is not a record of the calls that a meet makes. The
   writer reads it so, from the functions of the meet, which hand on
   a join that answers nothing: at the 72 no meet of the join of the
   uses calls a join, and at the 30 one does, and there the join
   that checks answers. NO CLOSED INSTANCE OF THE PREMISE IS ADDED
   TO THE TREE BY THIS UNIT.

   REACH (the tester's count of 28 November 2026, made in the
   compiler and not in the model: the compiler's Simplify with the
   n-way join, which is not its default, on the 1021 .fl test units
   of the tree). THE COUNT STANDS FOR THE PREMISE ON THE MEETS AND IS
   NOT THAT PREMISE: it is of the compiler's join, with the
   compiler's choices, and the premise is of the model's join with
   the repairs. Nothing proved ties the two. IT IS OF THOSE UNITS AND
   OF NO OTHER TERM.
   - What is counted: at each join of the uses of a continuation that
     Simplify makes, the n-way joins that start inside it (the join
     of uses itself left out), and at each of them the two parts of
     the check of FlambdaJoinMeetCheckedSpec.v as the tester's checker
     decides them. Part (a), from hooks in the compiler that report
     the variables that a join brings in or makes and keeps: a
     variable that a join defined with neither report would not be
     seen. Part (b), on the levels that the compiler cuts.
   - At the default level: 2516 joins of uses, each with one use
     that is not bottom. At 211 of them a join is made inside, and
     every such join passes. At 2305 no join is made inside. At none
     does a join inside fail.
   - At -O3: 3133 joins of uses. At 262 a join is made inside, and
     every such join passes. At 2871 no join is made inside. At none
     does a join inside fail.
   - In neither run is a join made inside a join of uses before the
     join of uses has its equations to add to the target.
   The three premises on the use have their own count, in the head of
   FlambdaJoinBroughtInSpec.v. The other premises are not counted:
   what is asked of the inputs, and what is asked of the valuation (a
   value for every variable that the use knows: that is about a run,
   and no count of what Simplify holds decides it).

   What this does not cover: what "READ THIS FIRST" says; and, as
   FlambdaJoinBroughtInSpec.v, a run in which a variable that the use
   knows has no value, the range of the valuation, and a use that is
   bottom. That every variable that the target KNOWS has a value is
   not stated (what is stated is of the variables that may occur in
   terms under the target, and of those that the source knows, that
   the use knows, or that the analysis has a definition for): it
   would follow if no meet of the join defined a variable, and that
   is not proved of the guarded meet here.

   Nothing is assumed beyond the premises of each statement. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList OxCamlOption.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaMapSpec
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

(* [join_with_admits_brought_in_statement] (FlambdaJoinBroughtInSpec.v)
   with the second contract of the meet asked on the runs admitted
   only; and the valuation of the target is of a run admitted. *)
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

(* The same as the predicate of the contract, for the runs with
   values: [join_with_admits_brought_in_on_statement] with the same
   premise changed. *)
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

(* The model's own meet, asked only where the first answers. *)
Definition guarded_meet (join_depth : nat) (fuel : fuels)
    : meet_expanded_head :=
  where_answers (checked_meet join_depth fuel) (own_meet join_depth fuel).

(* It answers what the meet made with the join that checks answers. *)
Definition guarded_meet_is_checked_statement : Prop :=
  ∀ (join_depth : nat) (fuel : fuels) (menv : Meet_env.t)
    (expanded1 expanded2 : Expanded_type.t),
    guarded_meet join_depth fuel menv expanded1 expanded2
    = checked_meet join_depth fuel menv expanded1 expanded2.

(* It keeps what a meet keeps, and has the contract of a meet on the
   runs admitted. *)
Definition guarded_meet_has_contracts_statement : Prop :=
  ∀ (join_depth : nat) (fuel : fuels),
    meet_expanded_head_keeps (guarded_meet join_depth fuel)
    ∧ meet_expanded_head_sound_on run_admitted (guarded_meet join_depth fuel).

(* ======================================================================== *)
(* The join of the uses and a meet that answers more                        *)
(* ======================================================================== *)

(* Wherever the join answers with a meet, it gives the same answer
   with a meet that answers more. *)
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

(* Where the join answers with the guarded meet, the model's own join
   answers the same. *)
Definition own_join_answers_statement : Prop :=
  ∀ (A : Type) (join_depth : nat) (fuel : fuels) (avoid : list variable)
    (inputs : join_inputs A) (target : Typing_env.t)
    (analysis : Analysis.t A),
    model_join_with Join_env.repaired_choices join_depth fuel
      (guarded_meet join_depth fuel) avoid inputs
    = Some (target, analysis) ->
    model_join Join_env.repaired_choices repaired_choices join_depth fuel
      avoid inputs
    = Some (target, analysis).

(* The sixth part, of the model's own join: where the join answers
   with the guarded meet, the model's own join answers that target
   and that analysis, and at a use that is not bottom and has the
   three premises, a valuation that satisfies the use and the source
   and is of a run with values extends to one that satisfies the
   target, as [join_on_runs_admits_statement] says. *)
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

(* The same as the predicate of the contract, for the runs with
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
