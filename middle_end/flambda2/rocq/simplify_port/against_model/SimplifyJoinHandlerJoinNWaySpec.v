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

(* THE ENVIRONMENT OF A HANDLER MADE FROM THE ENVIRONMENT OF THE FORK,
   UNDER THE N-WAY JOIN: a statement of [compute_handler_env] of
   Simplify (Join_points.v), beside SimplifyJoinHandlerJoinSpec.v,
   which it follows line for line but on the side where a join is
   made: there the join of typing environments answers no analysis;
   here it answers one, as the n-way join does (types/join_levels.ml 46
   to 58).

   WHICH JOIN AND WHICH MEET. The statements of this file are of
   Simplify run with the n-way join and the meet of
   types/meet_and_n_way_join.ml, which run together where
   Flambda_features.join_algorithm () answers N_way (for example with
   -flambda2-join-algorithm n-way, or with -flambda2-match-in-match).
   The default flags, at every optimisation level, run instead the
   binary join (types/join_levels_old.ml) and the meet of
   types/meet_and_join.ml; the model has neither, and these statements
   are not about the compiler run that way.

   WHICH CASE: every case but the one inlinable use of a continuation
   that is not recursive ([not_one_inlinable]); with no use or one,
   the join is made; with two uses or more, by cases on what the flag
   of the join at join points reads as ([flag_asks]), as in
   SimplifyJoinHandlerJoinSpec.v.

   WHAT IS ASKED WHERE THE JOIN IS MADE ([join_side_n_way]): the uses
   fit their applications ([uses_fit]); and, wherever the definition of
   the parameters returns on the environment of the fork after the
   lifted constants, the premises of the statement of [join] under the
   n-way join (SimplifyJoinPointsJoinNWaySpec.v) hold of what it
   returned: the extra arguments "Ok", no equation of a common
   subexpression propagated, the join of typing environments answering
   an analysis and an environment that read as the model's, related by
   [joined] to every reading of the source and of the uses, and THE
   ANALYSIS CREATING NO VARIABLE AT THE JOIN, so that no extra
   parameter is added (a run that creates one is NOT COVERED). Where
   no join is made, what SimplifyJoinHandlerJoinSpec.v asks
   ([no_join_side]).

   THE STATEMENT. Under the readings, the sixteen groups of
   contracts that it shows and all the premises: if the typing
   environment of the fork reads as [tenv] and the parameters as
   [params] and [kinds], then, IF THE FUNCTION RETURNS, the result is
   not the case of one inlinable use, has the extra parameters and
   arguments that were given, and the typing environment of its
   environment for the handler reads as an environment [target] of the
   model of which one of two things holds:
   - NO JOIN: there are two uses or more, and [target] has
     [handler_made] (SimplifyJoinHandlerNoJoinSpec.v);
   - A JOIN: there are a source, an environment for each use and an
     analysis, of the model, such that the source is [tenv] with the
     parameters defined ([params_defined]), the environment for each
     use is made of its application ([use_made]), and [joined] holds
     of the source, those environments, [target] and the analysis.
   THE STATEMENT IS TRUE OF EVERY RELATION [joined], ALSO OF ONE THAT
   NOTHING HAS: what a join answers is in the premise, and [joined] is
   what a statement that uses this one supposes of the answer
   (SimplifyTypesJoinGuaranteesOnSpec.v gives one: the contract of a
   join on the runs with values, of inputs whose uses are those
   environments in the reverse order). WHICH OF THE TWO HOLDS IS NOT
   SAID.

   NOT COVERED, beside what SimplifyJoinHandlerJoinSpec.v says is not:
   an analysis that creates a variable at the join; the three calls on
   nothing added of SimplifyJoinPointsJoinNWaySpec.v
   ([no_extra_params] of [EPA.empty], [empty_extension_keeps],
   [concat_empty]) are premises.

   NOT SAID: that the function returns; which of the two things holds;
   anything of the other fields of the environment of the handler,
   among them the analysis that it is given, and of [escapes].

   The proofs are in SimplifyJoinHandlerJoinNWayProofs.v. This file
   follows no file of the compiler; its premises name the calls that
   SimplifyJoinHandlerJoinSpec.v and SimplifyJoinPointsJoinNWaySpec.v
   name, each as a property of what a declared call returns. NO
   PROGRAM OF THE TEXT IS WRITTEN HERE. *)

From Stdlib Require Import ZArith List.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaMapSpec FlambdaValueSpec FlambdaSemanticsSpec FlambdaClosuresSpec
  FlambdaSubkindSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaBindingTime FlambdaTypingEnv
  FlambdaTypingEnvSpec FlambdaMeetSpec FlambdaMeetKeepsSpec FlambdaJoinEnv
  FlambdaJoinSpec.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.Join_points SimplifyPort.env.Downwards_env
  SimplifyPort.env.One_continuation_use.
From SimplifyPort.decl Require Apply_cont_rewrite_id Bound_parameters
  Continuation_extra_params_and_args Continuation_use_kind Downwards_env
  Flambda2_types Flambda_features Lifted_constant_state One_continuation_use
  Replay_history Scope Target_system.
From SimplifyPortAgainstModel Require Export SimplifyJoinHandlerJoinSpec
  SimplifyJoinPointsJoinNWaySpec.
From SimplifyPortAgainstModel Require Import SimplifyJoinHandlerNoJoinSpec
  SimplifyTypesJoinAnalysisSoundSpec.
Import ListNotations.

(* ======================================================================== *)
(* 1. The premises about the calls                                          *)
(* ======================================================================== *)

(* WHAT IS ASKED WHERE THE JOIN IS MADE, UNDER THE N-WAY JOIN: A PART
   OF THE PREMISE BELOW. The uses fit their applications; and,
   wherever the definition of the parameters returns, on the
   environment of the fork after the lifted constants, the premises of
   the statement of [join] about its calls hold of what it returned
   (SimplifyJoinPointsJoinNWaySpec.v), the answer with this property:
   [joined] holds of every source that the environment with the
   parameters defined reads as, of every list of environments that
   the environments made for the uses read as, of the answer and of
   the reading of the analysis. *)
Definition join_side_n_way (R : readings) (X : expr_readings)
    (J : join_readings)
    (an_reads :
       SimplifyPort.decl.Flambda2_types.Join_analysis.t rewrite_id ->
       Analysis.t rewrite_id -> Prop)
    (cut_after : option SimplifyPort.decl.Scope.t)
    (denv2 : SimplifyPort.decl.Downwards_env.t)
    (lifted : SimplifyPort.decl.Lifted_constant_state.t)
    (params' : SimplifyPort.decl.Bound_parameters.t)
    (extra : SimplifyPort.decl.Continuation_extra_params_and_args.t)
    (uses : list SimplifyPort.decl.One_continuation_use.t)
    (use_envs :
       list
         (tuple3 SimplifyPort.decl.Downwards_env.t rewrite_id
            SimplifyPort.decl.Continuation_use_kind.t))
    (params : list variable) (kinds : list (flambda_kind * param_subkind))
    (applications : list (Typing_env.t * list simple))
    (joined :
       Typing_env.t -> list Typing_env.t -> Typing_env.t ->
       Analysis.t rewrite_id -> Prop)
    : Prop :=
  uses_fit R X J params' params kinds uses applications
  /\ if_returns
       (SimplifyPort.decl.Downwards_env.define_parameters false denv2
          params')
       (fun denv3 =>
          extra_args_ok extra use_envs
          /\ cse_join_nothing X denv3 use_envs params'
          /\ at_the_join_call cut_after denv3 params' lifted extra
               (join_call_answers_with_analysis an_reads R X denv3 use_envs
                  (fun target analysis_m =>
                     forall (source : Typing_env.t)
                       (use_ms : list Typing_env.t),
                       env_reads R (denv_typing_env X denv3) source ->
                       use_envs_read R X use_envs use_ms ->
                       joined source use_ms target analysis_m))
          /\ at_the_join_call cut_after denv3 params' lifted extra
               (no_variable_created X denv3 use_envs)).

(* WHAT IS ASKED OF THE CALLS: A PREMISE, NOT COVERED BY A CONTRACT.
   IT IS NO RECORD OF ONE RUN. [handler_asks]
   (SimplifyJoinHandlerJoinSpec.v) with [join_side_n_way] where the
   join is made. *)
Definition handler_asks_n_way (R : readings) (X : expr_readings)
    (J : join_readings)
    (an_reads :
       SimplifyPort.decl.Flambda2_types.Join_analysis.t rewrite_id ->
       Analysis.t rewrite_id -> Prop)
    (replay : option (SimplifyPort.decl.Replay_history.t * bool))
    (cut_after : option SimplifyPort.decl.Scope.t) (is_recursive : bool)
    (env_at_fork : SimplifyPort.decl.Downwards_env.t)
    (lifted : SimplifyPort.decl.Lifted_constant_state.t)
    (params' : SimplifyPort.decl.Bound_parameters.t)
    (extra : SimplifyPort.decl.Continuation_extra_params_and_args.t)
    (uses : list SimplifyPort.decl.One_continuation_use.t)
    (params : list variable) (kinds : list (flambda_kind * param_subkind))
    (applications : list (Typing_env.t * list simple))
    (joined :
       Typing_env.t -> list Typing_env.t -> Typing_env.t ->
       Analysis.t rewrite_id -> Prop)
    : Prop :=
  use_envs_ask is_recursive params' uses
    (fun use_envs =>
       if_returns
         (SimplifyPort.decl.Downwards_env.with_replay_history replay
            env_at_fork)
         (fun denv1 =>
            if_returns
              (SimplifyPort.decl.Downwards_env.add_lifted_constant_state None
                 denv1 lifted)
              (fun denv2 =>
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

(* THE PREMISES, EACH BY ITS NAME. THE SIXTEEN GROUPS OF CONTRACTS,
   each a record of ASSUMED claims about declared calls of the
   compiler's text, at the readings that it takes, described in its
   file: [environments] (SimplifyTypingEnvContractsSpec.v);
   [parameters] (SimplifyJoinContractsSpec.v); [definitions]
   (SimplifyBindingSpec.v); [parameter_variables], [denv_texts] and
   [folds] (SimplifyJoinDefineContractsSpec.v); [use_texts] and
   [use_denv_texts] (SimplifyJoinUseEnvContractsSpec.v); [two_lists]
   and [unknown_types_texts] (SimplifyJoinUnknownTypesContractsSpec.v);
   [maps] and [handler_texts] (SimplifyJoinHandlerContractsSpec.v);
   [typing_env_texts] and [param_definitions]
   (SimplifyJoinHandlerOneUseContractsSpec.v); [join_calls]
   (SimplifyJoinPointsContractsSpec.v); [timed_calls]
   (SimplifyJoinHandlerJoinContractsSpec.v). THEN: [good] gives
   [use_good]; THE READINGS OF THE INPUTS: the typing environment of
   the fork reads as [tenv] and the parameters as [params] and [kinds]
   ([params_read], SimplifyJoinReadingsSpec.v); [typing_env_fits] of
   [tenv]; the parameters distinct and unknown to [tenv]; AND THE
   PREMISES NOT COVERED BY A CONTRACT, each stated by what declared
   calls return: [not_one_inlinable]; [no_extra_params] of the extra
   parameters given and of [EPA.empty]; [empty_extension_keeps];
   [concat_empty]; [handler_asks_n_way]. *)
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
                SimplifyPort.decl.Flambda2_types.Join_analysis.t rewrite_id ->
                Analysis.t rewrite_id -> Prop)
        (joined :
           Typing_env.t -> list Typing_env.t -> Typing_env.t ->
           Analysis.t rewrite_id -> Prop)
        (replay : option (SimplifyPort.decl.Replay_history.t * bool))
        (cut_after : option SimplifyPort.decl.Scope.t)
        (uses : list SimplifyPort.decl.One_continuation_use.t)
        (is_recursive : bool)
        (env_at_fork : SimplifyPort.decl.Downwards_env.t)
        (lifted : SimplifyPort.decl.Lifted_constant_state.t)
        (params' : SimplifyPort.decl.Bound_parameters.t)
        (extra : SimplifyPort.decl.Continuation_extra_params_and_args.t)
        (tenv : Typing_env.t) (params : list variable)
        (kinds : list (flambda_kind * param_subkind))
        (applications : list (Typing_env.t * list simple)),
        env_reads R (denv_typing_env X env_at_fork) tenv ->
        params_read X J params' params kinds ->
        typing_env_fits tenv ->
        NoDup params ->
        Forall (fun x => Typing_env.mem None tenv (Name_var x) = false)
          params ->
        not_one_inlinable is_recursive uses ->
        no_extra_params J extra ->
        no_extra_params J
          SimplifyPort.decl.Continuation_extra_params_and_args.empty ->
        empty_extension_keeps R ->
        concat_empty extra ->
        handler_asks_n_way R X J an_reads replay cut_after is_recursive
          env_at_fork lifted params' extra uses params kinds applications
          joined ->
        if_returns
          (SimplifyPort.Join_points.compute_handler_env replay cut_after uses
             is_recursive env_at_fork lifted params' extra)
          (fun result =>
             SimplifyPort.Join_points.is_single_inlinable_use result = false
             /\ SimplifyPort.Join_points.extra_params_and_args result = extra
             /\ exists target : Typing_env.t,
                  env_reads R
                    (denv_typing_env X
                       (SimplifyPort.Join_points.handler_env result))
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
