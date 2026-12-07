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

(* The theorem here, proved in SimplifyJoinPointsJoinProofs.v, is about
   [join] (Join_points.v), which [compute_handler_env] calls to make the
   environment of a handler by joining the environments of the uses of its
   continuation, starting from the environment at its definition.
   README.md explains the terms reading, contract, model and Rocq text of
   Simplify, and which join and which meet are meant.

   For a property [shown] of environments of the model, the theorem assumes
   that wherever the join of typing environments ([T.cut_and_n_way_join])
   returns on the arguments that [join_answers] names, it answers no
   analysis and an environment with a reading satisfying [shown]. Then, if
   [join] returns, it returns no analysis, the extra parameters and
   arguments it was given, and an environment whose typing environment has
   a reading satisfying [shown]. The default binary join
   (driver/oxcaml_flags.ml line 212) answers no analysis; the n-way join,
   the model's, answers one wherever it returns (types/join_levels.ml lines
   46 to 69): SimplifyJoinPointsJoinNWaySpec.v has the theorem for it.

   It also assumes eight groups of contracts, including [join_calls]
   (SimplifyJoinPointsContractsSpec.v), and three premises on calls that no
   contract covers: if the getter of the earlier extra parameters returns,
   their reading is empty ([no_extra_params], SimplifyJoinHandlerNoJoinSpec.v);
   each lookup of the extra arguments of a use that returns gives [Ok]
   ([extra_args_ok]); and the join of the equations of common subexpressions
   answers [None] if it returns ([cse_join_nothing]). *)

From Stdlib Require Import ZArith List.
From OxCamlFlambda2 Require Import FlambdaTermLanguage.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar FlambdaTypingEnv.
From Simplify Require Import Port_monad Kit_laws.
Require Simplify.Join_points.
From Simplify.decl Require Apply_cont_rewrite_id Bound_parameters
  Common_subexpression_elimination Continuation_extra_params_and_args
  Continuation_use_kind Downwards_env Flambda2_types Lifted_constant_state
  Name_occurrences Option Or_invalid Scope Symbol.
From SimplifyAgainstModel Require Export SimplifyJoinHandlerOneUseSpec
  SimplifyJoinPointsContractsSpec.
Import ListNotations.

(* ======================================================================== *)
(* 1. The premises about the calls                                          *)
(* ======================================================================== *)

(* [use_tes] gives the typing environment of each use, with its id and
   kind, in the order of the uses, as the join of typing environments
   receives them. *)
Definition use_tes (X : expr_readings)
    (use_envs :
       list
         (tuple3 Simplify.decl.Downwards_env.t
            Simplify.decl.Apply_cont_rewrite_id.t
            Simplify.decl.Continuation_use_kind.t))
    : list
        (tuple3 Simplify.decl.Flambda2_types.Typing_env.t
           Simplify.decl.Apply_cont_rewrite_id.t
           Simplify.decl.Continuation_use_kind.t) :=
  map
    (fun u =>
       match u with
       | T3 denv_use id kind => T3 (denv_typing_env X denv_use) id kind
       end)
    use_envs.

(* For the id of each use: if the getter of the extra arguments returns and
   the lookup of the id in its result then returns, the lookup gives [Ok]
   (Join_points.v lines 70 to 71; simplify/join_points.ml line 32). *)
Definition extra_args_ok
    (extra : Simplify.decl.Continuation_extra_params_and_args.t)
    (use_envs :
       list
         (tuple3 Simplify.decl.Downwards_env.t
            Simplify.decl.Apply_cont_rewrite_id.t
            Simplify.decl.Continuation_use_kind.t))
    : Prop :=
  forall (denv_use : Simplify.decl.Downwards_env.t)
    (id : Simplify.decl.Apply_cont_rewrite_id.t)
    (kind : Simplify.decl.Continuation_use_kind.t),
    In (T3 denv_use id kind) use_envs ->
    if_returns
      (Simplify.decl.Continuation_extra_params_and_args.extra_args extra)
      (fun args =>
         if_returns (Simplify.decl.Apply_cont_rewrite_id.Map.find id args)
           (fun answer =>
              exists l, answer = Simplify.decl.Or_invalid.Ok l)).

(* On each use, for every fuel and starting state, [get_te] and [get_cse]
   have the same outcome and final state as the getters of the use's typing
   environment and equations ([runs_as], SimplifyJoinPointsContractsSpec.v),
   and [get_id] returns the use's id and leaves the state unchanged. *)
Definition getters_of_uses
    (use_envs :
       list
         (tuple3 Simplify.decl.Downwards_env.t
            Simplify.decl.Apply_cont_rewrite_id.t
            Simplify.decl.Continuation_use_kind.t))
    (get_te :
       tuple3 Simplify.decl.Downwards_env.t
         Simplify.decl.Apply_cont_rewrite_id.t
         Simplify.decl.Continuation_use_kind.t ->
       M Simplify.decl.Flambda2_types.Typing_env.t)
    (get_id :
       tuple3 Simplify.decl.Downwards_env.t
         Simplify.decl.Apply_cont_rewrite_id.t
         Simplify.decl.Continuation_use_kind.t ->
       M Simplify.decl.Apply_cont_rewrite_id.t)
    (get_cse :
       tuple3 Simplify.decl.Downwards_env.t
         Simplify.decl.Apply_cont_rewrite_id.t
         Simplify.decl.Continuation_use_kind.t ->
       M Simplify.decl.Common_subexpression_elimination.t)
    : Prop :=
  forall (denv_use : Simplify.decl.Downwards_env.t)
    (id : Simplify.decl.Apply_cont_rewrite_id.t)
    (kind : Simplify.decl.Continuation_use_kind.t),
    In (T3 denv_use id kind) use_envs ->
    runs_as (get_te (T3 denv_use id kind))
      (Simplify.decl.Downwards_env.typing_env denv_use)
    /\ (forall (n : nat) (s : ocaml_state),
          run (get_id (T3 denv_use id kind)) n s = Returned id s)
    /\ runs_as (get_cse (T3 denv_use id kind))
         (Simplify.decl.Downwards_env.cse denv_use).

(* For some getters that satisfy [getters_of_uses], as the text's do: if the
   getter of the fork's equations returns and their join with those of the
   uses then returns, the join gives [None]. [cse_join_getters] carries this
   to the text's call (Join_points.v lines 235 to 245; simplify/join_points.ml
   lines 139 to 148). *)
Definition cse_join_nothing (X : expr_readings)
    (denv : Simplify.decl.Downwards_env.t)
    (use_envs :
       list
         (tuple3 Simplify.decl.Downwards_env.t
            Simplify.decl.Apply_cont_rewrite_id.t
            Simplify.decl.Continuation_use_kind.t))
    (params' : Simplify.decl.Bound_parameters.t) : Prop :=
  exists get_te get_id get_cse,
    getters_of_uses use_envs get_te get_id get_cse
    /\ if_returns (Simplify.decl.Downwards_env.cse denv)
         (fun cse =>
            if_returns
              (Simplify.decl.Common_subexpression_elimination.join
                 (denv_typing_env X denv) cse use_envs get_te get_id get_cse
                 params')
              (fun result => result = None)).

(* Wherever the join of typing environments returns on the fork's typing
   environment, the uses ([use_tes]), [params2], [cut], [consts] and no
   other allowed name, it answers no analysis and an environment with a
   reading satisfying [shown]. *)
Definition join_call_answers (R : readings) (X : expr_readings)
    (denv : Simplify.decl.Downwards_env.t)
    (use_envs :
       list
         (tuple3 Simplify.decl.Downwards_env.t
            Simplify.decl.Apply_cont_rewrite_id.t
            Simplify.decl.Continuation_use_kind.t))
    (shown : Typing_env.t -> Prop)
    (params2 : Simplify.decl.Bound_parameters.t)
    (cut : Simplify.decl.Scope.t)
    (consts : Simplify.decl.Symbol.Set_.t) : Prop :=
  if_returns
    (Simplify.decl.Flambda2_types.cut_and_n_way_join
       (denv_typing_env X denv) (use_tes X use_envs) params2 cut consts
       Simplify.decl.Name_occurrences.empty)
    (fun answer =>
       snd answer = None
       /\ exists target : Typing_env.t,
            env_reads R (fst answer) target /\ shown target).

(* Wherever the getter of the extra parameters returns, and appending them
   to [params'] returns, [join_call_answers] holds of the appended
   parameters. *)
Definition join_answers_from (R : readings) (X : expr_readings)
    (denv : Simplify.decl.Downwards_env.t)
    (params' : Simplify.decl.Bound_parameters.t)
    (use_envs :
       list
         (tuple3 Simplify.decl.Downwards_env.t
            Simplify.decl.Apply_cont_rewrite_id.t
            Simplify.decl.Continuation_use_kind.t))
    (extra : Simplify.decl.Continuation_extra_params_and_args.t)
    (shown : Typing_env.t -> Prop) (cut : Simplify.decl.Scope.t)
    (consts : Simplify.decl.Symbol.Set_.t) : Prop :=
  if_returns
    (Simplify.decl.Continuation_extra_params_and_args.extra_params extra)
    (fun extra_params =>
       if_returns
         (Simplify.decl.Bound_parameters.append params' extra_params)
         (fun params2 =>
            join_call_answers R X denv use_envs shown params2 cut consts)).

(* If the getters of the fork's scope and of the symbols lifted after the
   fork, and the choice of the scope to cut after, return, [join_answers_from]
   holds of their results (Join_points.v lines 227 to 230 and 270 to 277;
   simplify/join_points.ml lines 134 to 137 and 166 to 173). *)
Definition join_answers (R : readings) (X : expr_readings)
    (cut_after : option Simplify.decl.Scope.t)
    (denv : Simplify.decl.Downwards_env.t)
    (params' : Simplify.decl.Bound_parameters.t)
    (lifted : Simplify.decl.Lifted_constant_state.t)
    (use_envs :
       list
         (tuple3 Simplify.decl.Downwards_env.t
            Simplify.decl.Apply_cont_rewrite_id.t
            Simplify.decl.Continuation_use_kind.t))
    (extra : Simplify.decl.Continuation_extra_params_and_args.t)
    (shown : Typing_env.t -> Prop) : Prop :=
  if_returns (Simplify.decl.Downwards_env.get_continuation_scope denv)
    (fun definition_scope =>
       if_returns
         (Simplify.decl.Lifted_constant_state.all_defined_symbols lifted)
         (fun consts =>
            if_returns
              (Simplify.decl.Option.value cut_after definition_scope)
              (fun cut =>
                 join_answers_from R X denv params' use_envs extra shown cut
                   consts))).

(* ======================================================================== *)
(* 2. The statement                                                         *)
(* ======================================================================== *)

(* [denv] is the environment at the fork, [use_envs] the uses of the
   continuation and [extra] the extra parameters and arguments given. *)
Definition join_points_join_statement : Prop :=
  forall (R : readings) (X : expr_readings) (J : join_readings),
    parameters R X J ->
    denv_texts X ->
    folds ->
    two_lists ->
    maps ->
    typing_env_texts X ->
    param_definitions J ->
    join_calls ->
    forall (shown : Typing_env.t -> Prop)
      (cut_after : option Simplify.decl.Scope.t)
      (denv : Simplify.decl.Downwards_env.t)
      (params' : Simplify.decl.Bound_parameters.t)
      (lifted : Simplify.decl.Lifted_constant_state.t)
      (use_envs :
         list
           (tuple3 Simplify.decl.Downwards_env.t
              Simplify.decl.Apply_cont_rewrite_id.t
              Simplify.decl.Continuation_use_kind.t))
      (extra : Simplify.decl.Continuation_extra_params_and_args.t),
      no_extra_params J extra ->
      (* CR-someday mshinwell: [extra_args_ok] leaves out the runs in which the
         extra arguments of a use are Invalid, where [join] drops that use from
         the join. *)
      extra_args_ok extra use_envs ->
      (* CR-someday mshinwell: [cse_join_nothing] leaves out the runs in which
         an equation of a common subexpression is propagated to the handler. *)
      cse_join_nothing X denv use_envs params' ->
      (* CR-someday mshinwell: [join_answers] leaves out the runs in which the
         join of typing environments answers an analysis, as the n-way and the
         checked joins do (types/join_levels.ml lines 46 to 127). *)
      join_answers R X cut_after denv params' lifted use_envs extra shown ->
      if_returns
        (Simplify.Join_points.join cut_after denv params' lifted use_envs
           extra)
        (fun '(T3 handler_denv analysis extra') =>
           analysis = None
           /\ extra' = extra
           /\ exists target : Typing_env.t,
                env_reads R (denv_typing_env X handler_denv) target
                /\ shown target).
