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

(* THE JOIN AT A JOIN POINT, UNDER THE N-WAY JOIN: a statement of
   [join] of Simplify (Join_points.v) where the join of typing
   environments answers an analysis, beside
   SimplifyJoinPointsJoinSpec.v, which is of the runs where it answers
   none.

   WHICH JOIN AND WHICH MEET. The statements of this file are of
   Simplify run with the n-way join and the meet of
   types/meet_and_n_way_join.ml, which run together where
   Flambda_features.join_algorithm () answers N_way (for example with
   -flambda2-join-algorithm n-way, or with -flambda2-match-in-match).
   The default flags, at every optimisation level, run instead the
   binary join (types/join_levels_old.ml) and the meet of
   types/meet_and_join.ml; the model has neither, and these statements
   are not about the compiler run that way. Under the n-way join
   [T.cut_and_n_way_join] answers an analysis (types/join_levels.ml 46
   to 58); the binary join answers none.

   WHAT THE FUNCTION DOES ON THAT ARM (Join_points.v 133 to 217 and
   350 to 360; the OCaml original: simplify/join_points.ml 76 to 130
   and 242 to 252). After the join of typing environments it adds
   extra parameters from the analysis
   ([add_extra_params_from_join_analysis]): for each variable created
   at the join that has no canonical [Simple] at the normal mode in
   the environment of the handler and has a definition at the normal
   mode at every use, a new variable is made a parameter of the
   handler, with an equation that it is an alias of the variable
   created, and each use is given its definition there as the extra
   argument. Then it adds those to the extra parameters given.

   WHICH RUNS. THE STATEMENT IS OF THE RUNS IN WHICH:
   - THE ANALYSIS CREATES NO VARIABLE AT THE JOIN
     ([no_variable_created]): wherever the fold over the variables
     created at the join returns, with any function and from any
     value, it returns that value. SO NO EXTRA PARAMETER IS ADDED.
     This is stronger than that none is added: A RUN WHERE A VARIABLE
     IS CREATED IS NOT COVERED, also where it adds no parameter (the
     variable has a canonical [Simple], or no definition at some use).
     A run that adds one needs the rule of the model for a [Let_cont]
     with extra parameters (stated after this file).
   - THE PREMISES OF SimplifyJoinPointsJoinSpec.v but the one on the
     answer: no extra parameter from an earlier pass
     ([no_extra_params]), the extra arguments "Ok" at each use
     ([extra_args_ok]), and no equation of a common subexpression
     propagated ([cse_join_nothing]).
   - THREE CALLS ON NOTHING ADDED, not covered by a contract: the
     getter of the extra parameters of the empty extra parameters and
     arguments answers no parameter ([no_extra_params] of [EPA.empty]);
     adding the empty extension to a typing environment keeps every
     reading of it ([empty_extension_keeps]); adding the empty extra
     parameters and arguments to those given answers those given
     ([concat_empty]).

   THE STATEMENT. Under the readings, the nine groups of contracts that
   it shows and all the premises, for every property [shown] of an
   environment and an analysis of the model: if, wherever the join of
   typing environments returns on the typing environment of the fork,
   those of the uses and the parameters, it answers an analysis that
   reads as one of the model and an environment that reads as one,
   which have [shown] ([join_call_answers_with_analysis],
   SimplifyTypesJoinAnalysisSoundSpec.v), then, IF THE FUNCTION
   RETURNS, it returns an analysis that reads as one of the model, the
   extra parameters and arguments that it was given, and an environment
   whose typing environment reads as an environment of the model that
   has [shown] with that reading of the analysis. [shown] is what a
   caller supposes of the answer, and SimplifyTypesJoinGuaranteesOnSpec.v
   gives one.

   NOT SAID: that the function returns; anything of the other fields of
   the environment.

   The proofs are in SimplifyJoinPointsJoinNWayProofs.v. This file
   follows no file of the compiler; its premises about calls name
   calls of the Rocq text of Simplify (those of
   SimplifyJoinPointsJoinSpec.v, and Join_points.v 174, 207, 209 and
   356), each as a property of what a declared call returns. NO
   PROGRAM OF THE TEXT IS WRITTEN HERE. *)

From Stdlib Require Import ZArith List.
From OxCamlFlambda2 Require Import FlambdaModel.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar FlambdaTypingEnv
  FlambdaJoinEnv FlambdaJoinSpec.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.Join_points.
From SimplifyPort.decl Require Apply_cont_rewrite_id Bound_parameters
  Continuation_extra_params_and_args Continuation_use_kind Downwards_env
  Flambda2_types Flambda_kind Lifted_constant_state Name Name_occurrences
  Option Scope Symbol.
From SimplifyPortAgainstModel Require Export SimplifyJoinPointsJoinSpec
  SimplifyJoinUseEnvContractsSpec.
From SimplifyPortAgainstModel Require Import SimplifyJoinHandlerNoJoinSpec
  SimplifyTypesJoinAnalysisSoundSpec.
Import ListNotations.

Abbreviation rewrite_id := SimplifyPort.decl.Apply_cont_rewrite_id.t.

(* ======================================================================== *)
(* 1. The premises about the calls                                          *)
(* ======================================================================== *)

(* WHERE THE JOIN OF TYPING ENVIRONMENTS IS CALLED: wherever the getter
   of the scope of the fork returns, the getter of the symbols of the
   constants lifted after the fork, the choice of the scope to cut
   after, the getter of the extra parameters and the appending of them
   to the parameters, [P] holds of the parameters appended, the scope
   and the symbols. *)
Definition at_the_join_call
    (cut_after : option SimplifyPort.decl.Scope.t)
    (denv : SimplifyPort.decl.Downwards_env.t)
    (params' : SimplifyPort.decl.Bound_parameters.t)
    (lifted : SimplifyPort.decl.Lifted_constant_state.t)
    (extra : SimplifyPort.decl.Continuation_extra_params_and_args.t)
    (P : SimplifyPort.decl.Bound_parameters.t ->
         SimplifyPort.decl.Scope.t -> SimplifyPort.decl.Symbol.Set_.t ->
         Prop)
    : Prop :=
  if_returns (SimplifyPort.decl.Downwards_env.get_continuation_scope denv)
    (fun definition_scope =>
       if_returns
         (SimplifyPort.decl.Lifted_constant_state.all_defined_symbols lifted)
         (fun consts =>
            if_returns
              (SimplifyPort.decl.Option.value cut_after definition_scope)
              (fun cut =>
                 if_returns
                   (SimplifyPort.decl.Continuation_extra_params_and_args
                    .extra_params extra)
                   (fun extra_params =>
                      if_returns
                        (SimplifyPort.decl.Bound_parameters.append params'
                           extra_params)
                        (fun params2 => P params2 cut consts))))).

(* THE ANALYSIS CREATES NO VARIABLE AT THE JOIN: wherever the fold
   over the variables created at the join returns, with any function
   and from any value, it returns that value. *)
Definition creates_no_variable
    (a : SimplifyPort.decl.Flambda2_types.Join_analysis.t rewrite_id)
    : Prop :=
  forall (B : Type)
    (f : SimplifyPort.decl.Name.t ->
         SimplifyPort.decl.Flambda2_types.Join_analysis.Simples_at_join.t
           rewrite_id ->
         SimplifyPort.decl.Flambda_kind.t -> B -> M B)
    (init : B),
    if_returns
      (SimplifyPort.decl.Flambda2_types.Join_analysis
       .fold_variables_created_at_join f a init)
      (fun r => r = init).

(* A PREMISE ABOUT THE CALL, NOT COVERED BY A CONTRACT: wherever the
   join of typing environments returns, every analysis that it
   answers creates no variable at the join. *)
Definition no_variable_created (X : expr_readings)
    (denv : SimplifyPort.decl.Downwards_env.t)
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
       forall a : SimplifyPort.decl.Flambda2_types.Join_analysis.t rewrite_id,
         snd answer = Some a -> creates_no_variable a).

(* A PREMISE ABOUT A CALL, NOT COVERED BY A CONTRACT: wherever the
   addition of the empty extension to a typing environment returns,
   what it returns reads as every environment of the model that the
   one given read as. *)
Definition empty_extension_keeps (R : readings) : Prop :=
  forall (te : SimplifyPort.decl.Flambda2_types.Typing_env.t)
    (tenv : Typing_env.t),
    env_reads R te tenv ->
    if_returns
      (SimplifyPort.decl.Flambda2_types.Typing_env.add_env_extension te
         SimplifyPort.decl.Flambda2_types.Typing_env_extension.empty)
      (fun te' => env_reads R te' tenv).

(* A PREMISE ABOUT A CALL, NOT COVERED BY A CONTRACT: wherever the
   addition of the empty extra parameters and arguments to those given
   returns, it returns those given. *)
Definition concat_empty
    (extra : SimplifyPort.decl.Continuation_extra_params_and_args.t)
    : Prop :=
  if_returns
    (SimplifyPort.decl.Continuation_extra_params_and_args.concat extra
       SimplifyPort.decl.Continuation_extra_params_and_args.empty)
    (fun r => r = extra).

(* ======================================================================== *)
(* 2. The statement                                                         *)
(* ======================================================================== *)

(* THE PREMISES, EACH BY ITS NAME. THE NINE GROUPS OF CONTRACTS, each a
   record of ASSUMED claims about declared calls of the compiler's
   text, at the readings that it takes, described in its file:
   [parameters] (SimplifyJoinContractsSpec.v); [denv_texts] and
   [folds] (SimplifyJoinDefineContractsSpec.v); [two_lists]
   (SimplifyJoinUnknownTypesContractsSpec.v); [maps]
   (SimplifyJoinHandlerContractsSpec.v); [typing_env_texts] and
   [param_definitions] (SimplifyJoinHandlerOneUseContractsSpec.v);
   [use_denv_texts] (SimplifyJoinUseEnvContractsSpec.v); [join_calls]
   (SimplifyJoinPointsContractsSpec.v). THEN THE PREMISES NOT COVERED
   BY A CONTRACT, which the head of this file says, each stated by
   what declared calls return: [no_extra_params] of the extra
   parameters given, [extra_args_ok] and [cse_join_nothing]; at the
   join call ([at_the_join_call]), [join_call_answers_with_analysis]
   and [no_variable_created]; and the three calls on nothing added,
   [no_extra_params] of [EPA.empty], [empty_extension_keeps] and
   [concat_empty]. *)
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
              SimplifyPort.decl.Flambda2_types.Join_analysis.t rewrite_id ->
              Analysis.t rewrite_id -> Prop)
      (shown : Typing_env.t -> Analysis.t rewrite_id -> Prop)
      (cut_after : option SimplifyPort.decl.Scope.t)
      (denv : SimplifyPort.decl.Downwards_env.t)
      (params' : SimplifyPort.decl.Bound_parameters.t)
      (lifted : SimplifyPort.decl.Lifted_constant_state.t)
      (use_envs :
         list
           (tuple3 SimplifyPort.decl.Downwards_env.t rewrite_id
              SimplifyPort.decl.Continuation_use_kind.t))
      (extra : SimplifyPort.decl.Continuation_extra_params_and_args.t),
      no_extra_params J extra ->
      extra_args_ok extra use_envs ->
      cse_join_nothing X denv use_envs params' ->
      at_the_join_call cut_after denv params' lifted extra
        (join_call_answers_with_analysis an_reads R X denv use_envs shown) ->
      at_the_join_call cut_after denv params' lifted extra
        (no_variable_created X denv use_envs) ->
      no_extra_params J
        SimplifyPort.decl.Continuation_extra_params_and_args.empty ->
      empty_extension_keeps R ->
      concat_empty extra ->
      if_returns
        (SimplifyPort.Join_points.join cut_after denv params' lifted use_envs
           extra)
        (fun '(T3 handler_denv analysis extra') =>
           extra' = extra
           /\ exists (a : SimplifyPort.decl.Flambda2_types.Join_analysis.t
                         rewrite_id)
                (analysis_m : Analysis.t rewrite_id) (target : Typing_env.t),
                analysis = Some a
                /\ an_reads a analysis_m
                /\ env_reads R (denv_typing_env X handler_denv) target
                /\ shown target analysis_m).
