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

(* Three theorems about one call of [T.meet], proved in
   SimplifyTypesMeetPreservesProofs.v. README.md explains the terms reading,
   contract, model and [if_returns].

   Each theorem assumes [join_scoped_envs_keeps] of the join [join], which
   the model's join has (FlambdaJoinMeetFitsSpec.v). Each also assumes
   [meet_agrees_with_model] of the call (SimplifyTypesMeetSoundSpec.v): if
   the call returns, then for each reading of its environment there is a
   fuel at which [meet_to_prove], the model's n-way meet with three repairs,
   answers [Bottom] where the call does, and otherwise answers [Ok] with each
   reading of the type and environment that the call answers.

   The conclusions concern an [Ok] answer. Fix readings of both its type and
   its environment. The first theorem gives [meet_keeps]: the output
   environment preserves every reading of the input environment in the sense
   of [typing_env_kept]. The result type fits the output environment and has
   the first input's kind. The second gives these properties for the input
   reading [tenv] in its premises, under the restrictions of [meet_kept].
   The third gives [meet_names]: the output environment binds every name
   bound in the given input reading. *)

From Stdlib Require Import ZArith Bool List.
From Simplify Require Import Port_monad.
From Simplify.decl Require Flambda2_types.
From SimplifyAgainstModel Require Import SimplifyTypingEnvContractsSpec
  SimplifyTypesMeetSoundSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar FlambdaTypingEnv
  FlambdaMeetSpec FlambdaMeetKeepsSpec.
Import ListNotations.

(* Every reading [tenv] of [te] satisfies [meet_inputs_well_formed] with
   [t1] and [t2] (FlambdaMeetSpec.v): the premise of the model's statements
   about the meet. *)
Definition meet_inputs_fit (R : readings) (te : T.Typing_env.t)
    (t1 t2 : flambda_type) : Prop :=
  forall tenv : Typing_env.t,
    env_reads R te tenv -> meet_inputs_well_formed tenv t1 t2.

Definition types_meet_preserves_well_formed_statement : Prop :=
  forall (R : readings) (join : join_scoped_envs) (te : T.Typing_env.t)
    (ty1 ty2 : T.t) (t1 t2 : flambda_type),
    join_scoped_envs_keeps join ->
    type_reads R ty1 t1 ->
    type_reads R ty2 t2 ->
    meet_inputs_fit R te t1 t2 ->
    meet_agrees_with_model R join te ty1 ty2 t1 t2 ->
    meet_keeps R te ty1 ty2.

(* This states what the contract [meet_kept] claims, for the one call
   [T.meet te ty1 ty2]. *)
Definition types_meet_one_constant_preserves_well_formed_statement
    : Prop :=
  forall (R : readings) (join : join_scoped_envs) (te : T.Typing_env.t)
    (ty1 ty2 : T.t) (tenv : Typing_env.t) (t1 t2 : flambda_type),
    join_scoped_envs_keeps join ->
    meet_asked R te ty1 ty2 tenv t1 t2 ->
    meet_agrees_with_model R join te ty1 ty2 t1 t2 ->
    if_returns (T.meet te ty1 ty2)
      (fun answer =>
         forall (ty : T.t) (te' : T.Typing_env.t) (tenv' : Typing_env.t)
           (t : flambda_type),
           answer = Simplify.decl.Or_bottom.Ok (ty, te') ->
           env_reads R te' tenv' ->
           type_reads R ty t ->
           (* CR-someday mshinwell: This conclusion is only for a meet in
              which one type is an alias of a constant, and in which neither
              type met nor any type of the environment has an equation in an
              extension: the premises of [meet_kept].
              [types_meet_preserves_well_formed] gives it without them, from
              a premise on every reading. *)
           no_extensions tenv ->
           equation_names_with_kinds t1 = [] ->
           equation_names_with_kinds t2 = [] ->
           one_constant t1 \/ one_constant t2 ->
           typing_env_kept tenv tenv'
           /\ type_fits tenv' t /\ kind t = kind t1).

(* This states what the contract [meet_names] claims, for the one call
   [T.meet te ty1 ty2]. *)
Definition types_meet_preserves_names_statement : Prop :=
  forall (R : readings) (join : join_scoped_envs) (te : T.Typing_env.t)
    (ty1 ty2 : T.t) (tenv : Typing_env.t) (t1 t2 : flambda_type),
    join_scoped_envs_keeps join ->
    meet_asked R te ty1 ty2 tenv t1 t2 ->
    meet_agrees_with_model R join te ty1 ty2 t1 t2 ->
    if_returns (T.meet te ty1 ty2)
      (fun answer =>
         forall (ty : T.t) (te' : T.Typing_env.t) (tenv' : Typing_env.t)
           (t : flambda_type),
           answer = Simplify.decl.Or_bottom.Ok (ty, te') ->
           env_reads R te' tenv' ->
           type_reads R ty t ->
           forall n : name,
             Typing_env.mem None tenv n = true ->
             Typing_env.mem None tenv' n = true).
