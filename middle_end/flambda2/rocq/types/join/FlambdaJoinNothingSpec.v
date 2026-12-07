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


(* The meet can join typing environments to which nothing was added.

   This file is to be reviewed: the two statements. The proofs are in
   FlambdaJoinNothingProofs.v, which needs no review.

   When the meet compares two variants or two row-like structures, it can
   join the typing environments of the surviving alternatives. Consider
   a nonempty list of alternatives, each with the typing environment of
   the meet one scope further on and nothing added. The statements about
   the fuel of the meet assume [join_of_nothing] (FlambdaMeetDepthSpec.v):
   on such a list, the join returns the same result for every meet of
   expanded types it is given, and that result has the typing environment
   of the environment of the meet. The first statement says this of the
   model's join, [model_join_scoped_envs] (FlambdaJoinMeet.v), when the
   join of environments has fuel. The second shows why it needs fuel.

   Nothing is assumed beyond the premises of each statement. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList OxCamlOption.
From OxCamlFlambda2 Require Import FlambdaTermLanguage
  FlambdaContainerTypesSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar FlambdaTypingEnv
  FlambdaJoinEnv FlambdaMeetEnv FlambdaMeetSpec FlambdaJoinMeet.
Import ListNotations.

(* With fuel for the join of environments, [join_of_nothing] holds at any
   depth, for any test for recovering relations and any amounts of fuel
   for joining types and meeting them. The environment may be bottom. *)
Definition model_join_scoped_envs_of_nothing_statement : Prop :=
  ∀ (join_choices : Join_env.choices) (join_depth : nat) (fuel : fuels)
    (env : Meet_env.t) (scoped_envs : list Typing_env.t),
    fuel_of_env fuel <> 0%nat ->
    scoped_envs <> [] ->
    (∀ scoped : Typing_env.t,
      scoped ∈ scoped_envs ->
      scoped = Typing_env.increment_scope (Meet_env.typing_env env)) ->
    ∃ result : Meet_env.t,
      Meet_env.typing_env result = Meet_env.typing_env env
      ∧ ∀ mh : meet_expanded_head,
          model_join_scoped_envs join_choices join_depth fuel mh
            (Typing_env.current_scope (Meet_env.typing_env env)) env
            (Meet_env.typing_env env) scoped_envs
          = Some result.

(* On such a nonempty list, if the environment of the meet is not bottom
   and the join of environments has no fuel, the join returns [None].
   It checks the fuel before looking for types to join in the first round. *)
Definition model_join_scoped_envs_no_fuel_statement : Prop :=
  ∀ (join_choices : Join_env.choices) (join_depth : nat) (fuel : fuels)
    (mh : meet_expanded_head) (env : Meet_env.t)
    (scoped_envs : list Typing_env.t),
    fuel_of_env fuel = 0%nat ->
    Typing_env.is_bottom (Meet_env.typing_env env) = false ->
    scoped_envs <> [] ->
    (∀ scoped : Typing_env.t,
      scoped ∈ scoped_envs ->
      scoped = Typing_env.increment_scope (Meet_env.typing_env env)) ->
    model_join_scoped_envs join_choices join_depth fuel mh
      (Typing_env.current_scope (Meet_env.typing_env env)) env
      (Meet_env.typing_env env) scoped_envs
    = None.
