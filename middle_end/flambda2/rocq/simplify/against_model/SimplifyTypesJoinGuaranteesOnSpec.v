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

(* THE JOIN AT A JOIN POINT, WITH ITS ANALYSIS, HAS THE CONTRACT OF A
   JOIN ON RUNS ([join_guarantees_on], FlambdaModelJoinOnRunsSpec.v),
   FOR THE RUNS WITH VALUES.

   WHICH JOIN AND WHICH MEET. The statements of this file are of
   Simplify run with the n-way join and the meet of
   types/meet_and_n_way_join.ml, which run together where
   Flambda_features.join_algorithm () answers N_way (for example with
   -flambda2-join-algorithm n-way, or with -flambda2-match-in-match).
   The default flags, at every optimisation level, run instead the
   binary join (types/join_levels_old.ml) and the meet of
   types/meet_and_join.ml; the model has neither, and these statements
   are not about the compiler run that way. This file is the next step
   of SimplifyTypesJoinAnalysisSoundSpec.v.

   WHY. The statement of the exits of a body under a join
   (FlambdaModelJoinExitsSpec.v, [joined_exits_admit_statement]) asks
   [join_guarantees_on] of the target and the analysis. The statement
   of SimplifyTypesJoinAnalysisSoundSpec.v gives one of its six parts
   only, on conditions of the run of the join that no valuation of a
   use can be shown to have. Here the call gives all six, for the runs
   [run_with_values] (FlambdaJoinInTermsSpec.v: the static environment
   is valid, every variable that the use knows has a value, and the
   blocks that those variables hold have tags in range), which a
   valuation in range has WHERE THE STATIC ENVIRONMENT IS VALID
   ([known_in_range_run_statement], FlambdaModelJoinExitsSpec.v; and
   so [good_runs_in_range_statement] there, where the property of a
   use gives a valid static environment and a valuation in range). It
   is [model_join_with_guarantees_on_statement]
   (FlambdaModelJoinOnRunsSpec.v), taken to the call.

   OF ONE CALL of [T.cut_and_n_way_join] on the typing environment of
   the fork and those of the uses: wherever it returns, it answers an
   analysis [a] and an environment that reads as [target], [a] reads
   as an analysis [analysis_m] of the model, and for every reading of
   the fork and
   of the uses there are an [avoid] and inputs of the model, of that
   source and of those uses (in the reverse order, with their
   identifiers, as types/join_levels.ml 52 gives them: SO INDEX [i] OF
   THE INPUTS IS THE USE [n - 1 - i] OF THE LIST), for which
   [join_guarantees_on] holds of [target] and [analysis_m]
   ([join_guarantees_shown]).

   FROM PREMISES THAT STAY ASSUMED, counted outside this tree:
   - THE CALL ANSWERS AS THE MODEL'S, ON INPUTS THAT HAVE WHAT THE
     MODEL'S THEOREM ASKS BUT THE SYMBOLS AND THE SHAPE OF THE USES
     (THE TWO PREMISES AFTER THIS ONE), AND THE ANSWER PASSES THE
     TEST [kept_defined_at_uses_b] (FlambdaJoinInTermsSpec.v: a
     variable that the analysis defines and that the source does not
     know has a [Simple] at every use that is not bottom)
     ([join_agrees_with_model_on_inputs]). Beside the premise of
     SimplifyTypesJoinAnalysisSoundSpec.v it asks
     [uses_fit_otherwise] of the inputs (FlambdaJoinMeetFitsSpec.v),
     in the place of what it asked of the run, and the test; and no
     run. The test fails at 75 of 38454 calls (standard library, n-way).
   - A USE KNOWS NO SYMBOL THAT THE FORK DOES NOT
     ([uses_symbols_known_at_fork], SimplifyTypesJoinAnalysisSoundSpec.v).
   - A USE KNOWS THE VARIABLES THAT THE FORK KNOWS, AND NO OTHER
     ([uses_know_the_fork]; the model's [uses_know_the_source],
     FlambdaJoinInTermsSpec.v, of the readings). A USE THAT KNOWS A
     VARIABLE THAT THE FORK DOES NOT KNOW IS OUTSIDE (one that the body
     has bound between the fork and the application, for example) (by
     a count on the standard library: it holds at 18248 of 34691 calls
     with one use and 51 of 3763 with two uses or more).
   AND, OF THE MEET OF EXPANDED TYPES [mh] AT WHICH THE CALL ANSWERS AS
   THE MODEL'S: its two contracts ([meet_expanded_head_keeps],
   [meet_expanded_head_sound]).

   THE MEET IS ASSUMED. The theorems take the meet of expanded types
   that the join calls as given, with its two contracts
   ([meet_expanded_head_keeps], [meet_expanded_head_sound]). The model's
   own text of the compiler's meet (the compiler's choices, join depth
   5, fuel 20 of each kind) has not the second
   ([model_meet_not_sound_in_range_statement],
   FlambdaJoinMeetCarriedSpec.v 373 to 375), so at that meet the premise
   is false and the theorems say nothing of its calls; that does not
   refute them. It is not shown that a compiler term can give the meet
   the counterexample's inputs and valuation.

   NOT SAID: that the call returns; anything of the binary join. *)

From Stdlib Require Import ZArith Bool List.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From SimplifyPort Require Import Port_monad.
From SimplifyPort.decl Require Flambda2_types Bound_parameters Scope
  Symbol Name_occurrences Apply_cont_rewrite_id.
From SimplifyPortAgainstModel Require Import SimplifyJoinPointsJoinSpec
  SimplifyJoinHandlerJoinSpec SimplifyTypesJoinAnalysisSoundSpec
  FlambdaModelJoinOnRunsSpec.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaMapSpec
  FlambdaSemanticsSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypingEnv FlambdaTypingEnvSpec FlambdaTypingEnvInvariantSpec
  FlambdaJoinEnv FlambdaJoinSpec FlambdaMeetEnv FlambdaMeetSpec
  FlambdaJoinMeet FlambdaJoinMeetSpec FlambdaJoinMeetFitsSpec
  FlambdaJoinInTermsSpec.
Import ListNotations.

Abbreviation rewrite_id := SimplifyPort.decl.Apply_cont_rewrite_id.t.

(* The property of the two readings that the theorem gives: for every
   reading of the fork and of the uses, inputs of the model of that
   source and those uses, and the contract on the runs with values. *)
Definition join_guarantees_shown (R : readings) (X : expr_readings)
    (denv : SimplifyPort.decl.Downwards_env.t)
    (use_envs :
       list
         (tuple3 SimplifyPort.decl.Downwards_env.t rewrite_id
            SimplifyPort.decl.Continuation_use_kind.t))
    (target : Typing_env.t) (analysis_m : Analysis.t rewrite_id) : Prop :=
  forall (source_m : Typing_env.t) (use_ms : list Typing_env.t),
    env_reads R (denv_typing_env X denv) source_m ->
    use_envs_read R X use_envs use_ms ->
    exists (avoid : list variable) (inputs : join_inputs rewrite_id),
      source inputs = source_m
      /\ uses inputs = rev (combine (use_ids use_envs) use_ms)
      /\ join_guarantees_on
           (fun (_ : Index.t) (use : Typing_env.t) => run_with_values use)
           typing_env_invariant avoid inputs target analysis_m.

(* A PREMISE THAT STAYS ASSUMED, counted outside this tree: every
   variable that a reading of a use knows, the reading of the fork
   knows, and the other way. *)
Definition uses_know_the_fork (R : readings) (X : expr_readings)
    (denv : SimplifyPort.decl.Downwards_env.t)
    (use_envs :
       list
         (tuple3 SimplifyPort.decl.Downwards_env.t rewrite_id
            SimplifyPort.decl.Continuation_use_kind.t))
    : Prop :=
  forall (source_m : Typing_env.t) (use_ms : list Typing_env.t)
    (use : Typing_env.t) (x : variable),
    env_reads R (denv_typing_env X denv) source_m ->
    use_envs_read R X use_envs use_ms ->
    In use use_ms ->
    (knows use x <-> knows source_m x).

(* THE PREMISE THAT STAYS ASSUMED, of one call: wherever it returns, it
   answers an analysis and an environment that reads, the analysis
   reads as one of the model; and for every reading of the fork and of
   the uses there are inputs of the model, of that source and those
   uses (with their identifiers, in the reverse order), that have what
   the model's theorem asks but the symbols and the shape of the uses,
   on which the model's join answers those two readings, and the
   answer passes the test [kept_defined_at_uses_b]. *)
Definition join_agrees_with_model_on_inputs
    (an_reads :
       SimplifyPort.decl.Flambda2_types.Join_analysis.t rewrite_id ->
       Analysis.t rewrite_id -> Prop)
    (R : readings) (X : expr_readings)
    (join_choices : Join_env.choices) (join_depth : nat) (fuel : fuels)
    (mh : meet_expanded_head) (denv : SimplifyPort.decl.Downwards_env.t)
    (use_envs :
       list
         (tuple3 SimplifyPort.decl.Downwards_env.t rewrite_id
            SimplifyPort.decl.Continuation_use_kind.t))
    (params2 : SimplifyPort.decl.Bound_parameters.t)
    (cut : SimplifyPort.decl.Scope.t)
    (consts : SimplifyPort.decl.Symbol.Set_.t) : Prop :=
  if_returns
    (SimplifyPort.decl.Flambda2_types.cut_and_n_way_join
       (denv_typing_env X denv) (use_tes X use_envs) params2 cut consts
       SimplifyPort.decl.Name_occurrences.empty)
    (fun answer =>
       exists (a : SimplifyPort.decl.Flambda2_types.Join_analysis.t
                     rewrite_id)
         (analysis_m : Analysis.t rewrite_id) (target : Typing_env.t),
         snd answer = Some a
         /\ env_reads R (fst answer) target
         /\ an_reads a analysis_m
         /\ forall (source_m : Typing_env.t) (use_ms : list Typing_env.t),
              env_reads R (denv_typing_env X denv) source_m ->
              use_envs_read R X use_envs use_ms ->
              exists (avoid : list variable)
                (inputs : join_inputs rewrite_id),
                source inputs = source_m
                /\ uses inputs = rev (combine (use_ids use_envs) use_ms)
                /\ model_join_with join_choices join_depth fuel mh avoid
                     inputs
                   = Some (target, analysis_m)
                /\ environments_well_formed typing_env_invariant inputs
                /\ environments_without_bottom_types inputs
                /\ cuts_defined inputs
                /\ avoids_known avoid inputs
                /\ uses_kinded inputs
                /\ uses_agree_with_source_on_kinds inputs
                /\ typing_env_fits source_m
                /\ uses_fit_otherwise inputs
                /\ kept_defined_at_uses_b inputs analysis_m = true).

Definition types_join_guarantees_on_sound_statement : Prop :=
  forall (an_reads :
            SimplifyPort.decl.Flambda2_types.Join_analysis.t rewrite_id ->
            Analysis.t rewrite_id -> Prop)
    (R : readings) (X : expr_readings)
    (join_choices : Join_env.choices) (join_depth : nat) (fuel : fuels)
    (mh : meet_expanded_head) (denv : SimplifyPort.decl.Downwards_env.t)
    (use_envs :
       list
         (tuple3 SimplifyPort.decl.Downwards_env.t rewrite_id
            SimplifyPort.decl.Continuation_use_kind.t))
    (params2 : SimplifyPort.decl.Bound_parameters.t)
    (cut : SimplifyPort.decl.Scope.t)
    (consts : SimplifyPort.decl.Symbol.Set_.t),
    meet_expanded_head_keeps mh ->
    meet_expanded_head_sound mh ->
    uses_symbols_known_at_fork R X denv use_envs ->
    uses_know_the_fork R X denv use_envs ->
    join_agrees_with_model_on_inputs an_reads R X join_choices join_depth
      fuel mh denv use_envs params2 cut consts ->
    join_call_answers_with_analysis an_reads R X denv use_envs
      (join_guarantees_shown R X denv use_envs) params2 cut consts.
