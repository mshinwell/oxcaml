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

(* CR mshinwell: one definition of this file says calls of the
   compiler's text in their order: [at_the_join_call] is of the calls
   by which [join] reaches the join of typing environments (the getter
   of the scope of the fork, the symbols of the constants lifted after
   the fork, the choice of the scope to cut after, the extra parameters
   and their appending to the parameters;
   middle_end/flambda2/simplify/join_points.ml, lines 134 to 137 and
   166 to 173), as [join_answers] of SimplifyJoinPointsJoinSpec.v is.
   [no_variable_created], [creates_no_variable], [empty_extension_keeps]
   and [concat_empty] each name one declared call and say what it
   returns. They are statements of these proofs, not a transcription of
   that text as a function (PROVENANCE.md has the row). This file has
   the MIT header of an original file: are more credits owed? *)

(* The theorem here, proved in SimplifyJoinPointsJoinNWayProofs.v, is about
   [join] (Join_points.v), which makes the environment of a join point's
   handler, in the runs where the join of typing environments answers an
   analysis, as the n-way join does (types/join_levels.ml lines 46 to 58).
   SimplifyJoinPointsJoinSpec.v covers the runs where it answers none. README.md
   explains the terms reading, contract, model and Rocq text of Simplify, and
   which join and which meet the statements are about.

   With an analysis, [join] adds extra parameters (Join_points.v lines 133 to
   217 and 350 to 360; simplify/join_points.ml lines 76 to 130 and 242 to 252):
   for each variable created at the join that has no canonical simple at the
   normal name mode in the handler's environment and has a definition at the
   normal name mode at every use, the handler gets a new parameter that aliases
   the variable, and [join] records each use's definition as that use's extra
   argument.

   The theorem assumes that the join of typing environments, wherever it returns
   on the fork and the uses, answers an analysis and an environment with
   readings of which [shown] holds ([join_call_answers_with_analysis]). If
   [join] then returns, it returns the extra parameters and arguments it was
   given, an analysis with a reading [analysis_m], and an environment whose
   typing environment has a reading [target] such that [shown target analysis_m]
   holds. It also assumes nine groups of contracts, [no_extra_params],
   [extra_args_ok], [cse_join_nothing], that the analysis creates no variable at
   the join, and three claims on calls that add nothing. *)

From Stdlib Require Import ZArith List.
From OxCamlFlambda2 Require Import FlambdaTermLanguage.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar FlambdaTypingEnv
  FlambdaJoinEnv FlambdaJoinSpec.
From Simplify Require Import Port_monad Kit_laws.
Require Simplify.Join_points.
From Simplify.decl Require Apply_cont_rewrite_id Bound_parameters
  Continuation_extra_params_and_args Continuation_use_kind Downwards_env
  Flambda2_types Flambda_kind Lifted_constant_state Name Name_occurrences
  Option Scope Symbol.
From SimplifyAgainstModel Require Export SimplifyJoinPointsJoinSpec
  SimplifyJoinUseEnvContractsSpec.
From SimplifyAgainstModel Require Import SimplifyJoinHandlerNoJoinSpec
  SimplifyTypesJoinAnalysisSoundSpec.
Import ListNotations.

Abbreviation rewrite_id := Simplify.decl.Apply_cont_rewrite_id.t.

(* ======================================================================== *)
(* 1. The premises about the calls                                          *)
(* ======================================================================== *)

(* Wherever the calls that [join] makes before the join of typing
   environments return (the getter of the scope of the fork, the symbols of
   the constants lifted after the fork, the choice of the scope to cut
   after, the getter of the extra parameters and their appending to
   [params']), [P] holds of the appended parameters, the scope and the
   symbols. *)
Definition at_the_join_call
    (cut_after : option Simplify.decl.Scope.t)
    (denv : Simplify.decl.Downwards_env.t)
    (params' : Simplify.decl.Bound_parameters.t)
    (lifted : Simplify.decl.Lifted_constant_state.t)
    (extra : Simplify.decl.Continuation_extra_params_and_args.t)
    (P : Simplify.decl.Bound_parameters.t ->
         Simplify.decl.Scope.t -> Simplify.decl.Symbol.Set_.t ->
         Prop)
    : Prop :=
  if_returns (Simplify.decl.Downwards_env.get_continuation_scope denv)
    (fun definition_scope =>
       if_returns
         (Simplify.decl.Lifted_constant_state.all_defined_symbols lifted)
         (fun consts =>
            if_returns
              (Simplify.decl.Option.value cut_after definition_scope)
              (fun cut =>
                 if_returns
                   (Simplify.decl.Continuation_extra_params_and_args
                    .extra_params extra)
                   (fun extra_params =>
                      if_returns
                        (Simplify.decl.Bound_parameters.append params'
                           extra_params)
                        (fun params2 => P params2 cut consts))))).

(* The analysis [a] creates no variable at the join: wherever the fold over
   the variables created at the join returns, for any function and initial
   value, it returns the initial value. *)
Definition creates_no_variable
    (a : Simplify.decl.Flambda2_types.Join_analysis.t rewrite_id)
    : Prop :=
  forall (B : Type)
    (f : Simplify.decl.Name.t ->
         Simplify.decl.Flambda2_types.Join_analysis.Simples_at_join.t
           rewrite_id ->
         Simplify.decl.Flambda_kind.t -> B -> M B)
    (init : B),
    if_returns
      (Simplify.decl.Flambda2_types.Join_analysis
       .fold_variables_created_at_join f a init)
      (fun r => r = init).

(* Wherever the join of typing environments returns, any analysis that it
   answers creates no variable at the join. *)
Definition no_variable_created (X : expr_readings)
    (denv : Simplify.decl.Downwards_env.t)
    (use_envs :
       list
         (tuple3 Simplify.decl.Downwards_env.t rewrite_id
            Simplify.decl.Continuation_use_kind.t))
    (params2 : Simplify.decl.Bound_parameters.t)
    (cut : Simplify.decl.Scope.t)
    (consts : Simplify.decl.Symbol.Set_.t) : Prop :=
  if_returns
    (Simplify.decl.Flambda2_types.cut_and_n_way_join
       (denv_typing_env X denv) (use_tes X use_envs) params2 cut consts
       Simplify.decl.Name_occurrences.empty)
    (fun answer =>
       forall a : Simplify.decl.Flambda2_types.Join_analysis.t rewrite_id,
         snd answer = Some a -> creates_no_variable a).

(* Wherever adding the empty extension to a typing environment returns, the
   result has every reading of the environment given. *)
Definition empty_extension_keeps (R : readings) : Prop :=
  forall (te : Simplify.decl.Flambda2_types.Typing_env.t)
    (tenv : Typing_env.t),
    env_reads R te tenv ->
    if_returns
      (Simplify.decl.Flambda2_types.Typing_env.add_env_extension te
         Simplify.decl.Flambda2_types.Typing_env_extension.empty)
      (fun te' => env_reads R te' tenv).

(* Wherever concatenating [extra] with the empty extra parameters and
   arguments returns, it returns [extra]. *)
Definition concat_empty
    (extra : Simplify.decl.Continuation_extra_params_and_args.t)
    : Prop :=
  if_returns
    (Simplify.decl.Continuation_extra_params_and_args.concat extra
       Simplify.decl.Continuation_extra_params_and_args.empty)
    (fun r => r = extra).

(* ======================================================================== *)
(* 2. The statement                                                         *)
(* ======================================================================== *)

(* The nine groups of contracts are declared in SimplifyJoinContractsSpec.v
   ([parameters]), SimplifyJoinDefineContractsSpec.v ([denv_texts],
   [folds]), SimplifyJoinUnknownTypesContractsSpec.v ([two_lists]),
   SimplifyJoinHandlerContractsSpec.v ([maps]),
   SimplifyJoinHandlerOneUseContractsSpec.v ([typing_env_texts],
   [param_definitions]), SimplifyJoinUseEnvContractsSpec.v
   ([use_denv_texts]) and SimplifyJoinPointsContractsSpec.v ([join_calls]).
   No contract covers the other premises; each states what declared calls
   of the Rocq text of Simplify return (those of SimplifyJoinPointsJoinSpec.v
   and Join_points.v lines 174, 211, 215 and 361). [an_reads] gives
   readings of analyses, and [shown] is any property of an environment and
   an analysis of the model. The three claims on calls that add nothing are
   [no_extra_params] of the empty extra parameters and arguments
   ([EPA.empty]), [empty_extension_keeps] and [concat_empty]. *)
Definition join_points_join_n_way_correct_statement : Prop :=
  forall (R : readings) (X : expr_readings) (J : join_readings),
    parameters R X J ->
    denv_texts X ->
    folds ->
    two_lists ->
    maps ->
    typing_env_texts X ->
    use_denv_texts X ->
    param_definitions J ->
    join_calls ->
    forall (an_reads :
              Simplify.decl.Flambda2_types.Join_analysis.t rewrite_id ->
              Analysis.t rewrite_id -> Prop)
      (shown : Typing_env.t -> Analysis.t rewrite_id -> Prop)
      (cut_after : option Simplify.decl.Scope.t)
      (denv : Simplify.decl.Downwards_env.t)
      (params' : Simplify.decl.Bound_parameters.t)
      (lifted : Simplify.decl.Lifted_constant_state.t)
      (use_envs :
         list
           (tuple3 Simplify.decl.Downwards_env.t rewrite_id
              Simplify.decl.Continuation_use_kind.t))
      (extra : Simplify.decl.Continuation_extra_params_and_args.t),
      no_extra_params J extra ->
      extra_args_ok extra use_envs ->
      cse_join_nothing X denv use_envs params' ->
      at_the_join_call cut_after denv params' lifted extra
        (join_call_answers_with_analysis an_reads R X denv use_envs shown) ->
      (* CR-someday mshinwell: This premise leaves out the runs in which the
         analysis creates a variable at the join, including those where no
         extra parameter is added. A run that adds one needs the model's
         rule for a [Let_cont] with extra parameters. *)
      at_the_join_call cut_after denv params' lifted extra
        (no_variable_created X denv use_envs) ->
      no_extra_params J
        Simplify.decl.Continuation_extra_params_and_args.empty ->
      empty_extension_keeps R ->
      concat_empty extra ->
      if_returns
        (Simplify.Join_points.join cut_after denv params' lifted use_envs
           extra)
        (fun '(T3 handler_denv analysis extra') =>
           extra' = extra
           /\ exists (a : Simplify.decl.Flambda2_types.Join_analysis.t
                         rewrite_id)
                (analysis_m : Analysis.t rewrite_id) (target : Typing_env.t),
                analysis = Some a
                /\ an_reads a analysis_m
                /\ env_reads R (denv_typing_env X handler_denv) target
                /\ shown target analysis_m).
