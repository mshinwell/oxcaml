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

(* CR mshinwell: two definitions of this file say calls of the
   compiler's text in their order: [handler_asks_n_way] is of the calls
   by which [compute_handler_env] starts from the environment of the
   fork (the environments of the uses, DE.with_replay_history,
   DE.add_lifted_constant_state, the flag of the join at join points;
   middle_end/flambda2/simplify/join_points.ml, lines 387 to 402), as
   [handler_asks] of SimplifyJoinHandlerJoinSpec.v is; and
   [join_side_n_way] of DE.define_parameters then the calls of [join]
   (lines 405 to 408, and 134 to 137 and 166 to 173 through
   [at_the_join_call] of SimplifyJoinPointsJoinNWaySpec.v).
   They are statements of these proofs, not a transcription of that
   text as a function (PROVENANCE.md has the row). This file has the
   MIT header of an original file: are more credits owed? *)

(* The theorem here, proved in SimplifyJoinHandlerJoinNWayProofs.v, is about
   [compute_handler_env] (Join_points.v), which makes the environment of a
   handler from the environment at the fork, the [Let_cont] whose body holds
   the uses. It is about the n-way join, whose join of typing environments
   answers an analysis (types/join_levels.ml 46 to 58). The compiler runs
   it, with the meet of types/meet_and_n_way_join.ml, where
   Flambda_features.join_algorithm () answers N_way; by default it runs the
   binary join of types/join_levels_old.ml and the meet of
   types/meet_and_join.ml, which the model does not have. README.md explains
   the terms reading, contract, model and Rocq text of Simplify.

   If the function returns, its result is not marked as a single inlinable
   use, its extra parameters and arguments are those given, and the typing
   environment of its handler's environment has a reading [target]. Either
   there are two uses or more and [handler_made] holds of [target]
   (SimplifyJoinHandlerNoJoinSpec.v), or [joined] holds of a source,
   environments for the uses, [target] and an analysis. The source is [tenv]
   with the parameters defined ([params_defined]), and the environment of
   each use is made from its application ([use_made]).

   The theorem assumes sixteen groups of contracts, a reading [tenv] of the
   fork's typing environment with [typing_env_fits], [params_read] of the
   parameters, that the parameter variables are distinct and that [tenv] does
   not bind them, and premises on declared calls, listed at the statement.
   [joined] is a parameter, assumed of readings of what the join answers. *)

From Stdlib Require Import ZArith List.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaContainerTypesSpec FlambdaValueSpec FlambdaSemanticsSpec FlambdaClosuresSpec
  FlambdaSubkindSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaBindingTime FlambdaTypingEnv
  FlambdaTypingEnvSpec FlambdaMeetSpec FlambdaMeetKeepsSpec FlambdaJoinEnv
  FlambdaJoinSpec.
From Simplify Require Import Port_monad Kit_laws.
Require Simplify.Join_points Simplify.env.Downwards_env
  Simplify.env.One_continuation_use.
From Simplify.decl Require Apply_cont_rewrite_id Bound_parameters
  Continuation_extra_params_and_args Continuation_use_kind Downwards_env
  Flambda2_types Flambda_features Lifted_constant_state One_continuation_use
  Replay_history Scope Target_system.
From SimplifyAgainstModel Require Export SimplifyJoinHandlerJoinSpec
  SimplifyJoinPointsJoinNWaySpec.
From SimplifyAgainstModel Require Import SimplifyJoinHandlerNoJoinSpec
  SimplifyTypesJoinAnalysisSoundSpec.
Import ListNotations.

(* ======================================================================== *)
(* 1. The premises about the calls                                          *)
(* ======================================================================== *)

(* What is asked where the join is made: [uses_fit], and four conditions
   wherever DE.define_parameters returns. One is that, wherever the join
   returns, it answers an environment and an analysis with readings of which
   [joined] holds, for every reading of the source and of the uses. *)
Definition join_side_n_way (R : readings) (X : expr_readings)
    (J : join_readings)
    (an_reads :
       Simplify.decl.Flambda2_types.Join_analysis.t rewrite_id ->
       Analysis.t rewrite_id -> Prop)
    (cut_after : option Simplify.decl.Scope.t)
    (denv2 : Simplify.decl.Downwards_env.t)
    (lifted : Simplify.decl.Lifted_constant_state.t)
    (params' : Simplify.decl.Bound_parameters.t)
    (extra : Simplify.decl.Continuation_extra_params_and_args.t)
    (uses : list Simplify.decl.One_continuation_use.t)
    (use_envs :
       list
         (tuple3 Simplify.decl.Downwards_env.t rewrite_id
            Simplify.decl.Continuation_use_kind.t))
    (params : list variable) (kinds : list (flambda_kind * param_subkind))
    (applications : list (Typing_env.t * list simple))
    (joined :
       Typing_env.t -> list Typing_env.t -> Typing_env.t ->
       Analysis.t rewrite_id -> Prop)
    : Prop :=
  uses_fit R X J params' params kinds uses applications
  /\ if_returns
       (Simplify.decl.Downwards_env.define_parameters false denv2
          params')
       (fun denv3 =>
          (* CR-someday mshinwell: [extra_args_ok] leaves out the runs in which
             the extra arguments of some use are invalid. *)
          extra_args_ok extra use_envs
          (* CR-someday mshinwell: [cse_join_nothing] leaves out the runs in
             which the join of the equations of common subexpressions answers
             some equations. *)
          /\ cse_join_nothing X denv3 use_envs params'
          /\ at_the_join_call cut_after denv3 params' lifted extra
               (join_call_answers_with_analysis an_reads R X denv3 use_envs
                  (fun target analysis_m =>
                     forall (source : Typing_env.t)
                       (use_ms : list Typing_env.t),
                       env_reads R (denv_typing_env X denv3) source ->
                       use_envs_read R X use_envs use_ms ->
                       joined source use_ms target analysis_m))
          (* CR-someday mshinwell: [no_variable_created] leaves out the runs in
             which the analysis that the join answers creates a variable at the
             join. *)
          /\ at_the_join_call cut_after denv3 params' lifted extra
               (no_variable_created X denv3 use_envs)).

(* The premise on what the declared calls of [compute_handler_env] return:
   [handler_asks] (SimplifyJoinHandlerJoinSpec.v), with [join_side_n_way]
   where the join is made. [flag_asks] asks [join_side_n_way] with no use or
   one, and with two uses or more it asks [join_side_n_way] where the flag
   of the join at join points is true and [no_join_side] where it is
   false. *)
Definition handler_asks_n_way (R : readings) (X : expr_readings)
    (J : join_readings)
    (an_reads :
       Simplify.decl.Flambda2_types.Join_analysis.t rewrite_id ->
       Analysis.t rewrite_id -> Prop)
    (replay : option (Simplify.decl.Replay_history.t * bool))
    (cut_after : option Simplify.decl.Scope.t) (is_recursive : bool)
    (env_at_fork : Simplify.decl.Downwards_env.t)
    (lifted : Simplify.decl.Lifted_constant_state.t)
    (params' : Simplify.decl.Bound_parameters.t)
    (extra : Simplify.decl.Continuation_extra_params_and_args.t)
    (uses : list Simplify.decl.One_continuation_use.t)
    (params : list variable) (kinds : list (flambda_kind * param_subkind))
    (applications : list (Typing_env.t * list simple))
    (joined :
       Typing_env.t -> list Typing_env.t -> Typing_env.t ->
       Analysis.t rewrite_id -> Prop)
    : Prop :=
  use_envs_ask is_recursive params' uses
    (fun use_envs =>
       if_returns
         (Simplify.decl.Downwards_env.with_replay_history replay
            env_at_fork)
         (fun denv1 =>
            if_returns
              (Simplify.decl.Downwards_env.add_lifted_constant_state None
                 denv1 lifted)
              (fun denv2 =>
                 (* CR-someday mshinwell: The conjunct on [env_reads] after
                    [add_lifted_constant_state] leaves out the runs in which the
                    addition of the lifted constants loses a reading of the
                    typing environment. *)
                 (forall tenv : Typing_env.t,
                    env_reads R (denv_typing_env X denv1) tenv ->
                    env_reads R (denv_typing_env X denv2) tenv)
                 /\ flag_asks uses
                      (join_side_n_way R X J an_reads cut_after denv2 lifted
                         params' extra uses use_envs params kinds
                         applications joined)
                      (no_join_side R X J denv2 params')))).

(* ======================================================================== *)
(* 2. The statement                                                         *)
(* ======================================================================== *)

(* The premises on declared calls are [not_one_inlinable],
   [no_extra_params] of the extra parameters given and of the empty ones,
   [empty_extension_keeps], [concat_empty] and [handler_asks_n_way]. *)
Definition compute_handler_env_at_fork_n_way_correct_statement : Prop :=
  forall (R : readings) (X : expr_readings) (J : join_readings),
    environments R (name_of J) (subkind_of X) ->
    parameters R X J ->
    definitions R (name_of J) (var_of J) kind_of ->
    parameter_variables J ->
    denv_texts X ->
    folds ->
    use_texts X ->
    use_denv_texts X ->
    two_lists ->
    maps ->
    handler_texts X ->
    typing_env_texts X ->
    param_definitions J ->
    join_calls ->
    timed_calls ->
    unknown_types_texts X ->
    forall good : Typing_env.t -> static_env -> env -> Prop,
      (forall (tenv : Typing_env.t) (statics : static_env) (valuation : env),
         good tenv statics valuation -> use_good tenv statics valuation) ->
      forall (an_reads :
                Simplify.decl.Flambda2_types.Join_analysis.t rewrite_id ->
                Analysis.t rewrite_id -> Prop)
        (joined :
           Typing_env.t -> list Typing_env.t -> Typing_env.t ->
           Analysis.t rewrite_id -> Prop)
        (replay : option (Simplify.decl.Replay_history.t * bool))
        (cut_after : option Simplify.decl.Scope.t)
        (uses : list Simplify.decl.One_continuation_use.t)
        (is_recursive : bool)
        (env_at_fork : Simplify.decl.Downwards_env.t)
        (lifted : Simplify.decl.Lifted_constant_state.t)
        (params' : Simplify.decl.Bound_parameters.t)
        (extra : Simplify.decl.Continuation_extra_params_and_args.t)
        (tenv : Typing_env.t) (params : list variable)
        (kinds : list (flambda_kind * param_subkind))
        (applications : list (Typing_env.t * list simple)),
        env_reads R (denv_typing_env X env_at_fork) tenv ->
        params_read X J params' params kinds ->
        typing_env_fits tenv ->
        NoDup params ->
        Forall (fun x => Typing_env.mem None tenv (Name_var x) = false)
          params ->
        (* CR-someday mshinwell: This premise leaves out the one inlinable use
           of a continuation that is not recursive. *)
        not_one_inlinable is_recursive uses ->
        (* CR-someday mshinwell: This premise leaves out the runs in which the
           extra parameters and arguments given hold a parameter. *)
        no_extra_params J extra ->
        no_extra_params J
          Simplify.decl.Continuation_extra_params_and_args.empty ->
        empty_extension_keeps R ->
        concat_empty extra ->
        handler_asks_n_way R X J an_reads replay cut_after is_recursive
          env_at_fork lifted params' extra uses params kinds applications
          joined ->
        if_returns
          (Simplify.Join_points.compute_handler_env replay cut_after uses
             is_recursive env_at_fork lifted params' extra)
          (fun result =>
             Simplify.Join_points.is_single_inlinable_use result = false
             /\ Simplify.Join_points.extra_params_and_args result = extra
             /\ exists target : Typing_env.t,
                  env_reads R
                    (denv_typing_env X
                       (Simplify.Join_points.handler_env result))
                    target
                  /\ ((2 <= Datatypes.length uses
                       /\ handler_made tenv params kinds target)
                      \/ exists (source : Typing_env.t)
                           (use_ms : list Typing_env.t)
                           (analysis_m : Analysis.t rewrite_id),
                           params_defined tenv params (map fst kinds) source
                           /\ Forall2
                                (fun application use_m =>
                                   use_made good (fst application) params
                                     kinds (snd application) use_m)
                                applications use_ms
                           /\ joined source use_ms target analysis_m)).
