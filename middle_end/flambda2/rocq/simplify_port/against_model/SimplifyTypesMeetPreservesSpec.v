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

(* WHAT A MEET THAT ANSWERS AS THE MODEL'S KEEPS.

   Of [T.meet], from the premise that stays assumed of
   SimplifyTypesMeetSoundSpec.v: the call answers as [meet_to_prove], the
   model's n-way meet with three repairs, of a join [join]
   ([meet_agrees_with_model]), OF ONE CALL. The join is asked only the
   half of its contract that is not about values ([join_scoped_envs_keeps],
   rocq/types/meet/FlambdaMeetKeepsSpec.v), WHICH THE MODEL'S JOIN HAS
   (rocq/types/join/FlambdaJoinMeetFitsSpec.v,
   [model_join_scoped_envs_keeps_outright_statement]).

   Given that: [meet_keeps] of one call (a premise about a run in
   SimplifyTypingEnvContractsSpec.v), where every reading of the
   environment given and the two types are inputs of which the
   model's meet speaks; and what the fields [meet_kept] and
   [meet_names] say of one call. PER CALL, not of every call as the
   fields are: the premise is known false at some calls (below), and a
   premise of every call would then give nothing at any. The model
   needs none of the premises of [meet_kept]
   (one constant, no extension): they are there because the compiler
   is known false without them (the head of
   SimplifyTypingEnvContractsSpec.v, 2), so THE PREMISE OF THIS FILE
   IS KNOWN FALSE OF THE COMPILER THERE, beside the step of [Get_tag]
   (SimplifyTypesMeetSoundSpec.v). *)

From Stdlib Require Import ZArith Bool List.
From SimplifyPort Require Import Port_monad.
From SimplifyPort.decl Require Flambda2_types.
From SimplifyPortAgainstModel Require Import SimplifyTypingEnvContractsSpec
  SimplifyTypesMeetSoundSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar FlambdaTypingEnv
  FlambdaMeetSpec FlambdaMeetKeepsSpec.
Import ListNotations.

(* What the model asks of the inputs, of every reading of the
   environment given. *)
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

(* What [meet_kept] says of one call. *)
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
           answer = SimplifyPort.decl.Or_bottom.Ok (ty, te') ->
           env_reads R te' tenv' ->
           type_reads R ty t ->
           no_extensions tenv ->
           equation_names_with_kinds t1 = [] ->
           equation_names_with_kinds t2 = [] ->
           one_constant t1 \/ one_constant t2 ->
           typing_env_kept tenv tenv'
           /\ type_fits tenv' t /\ kind t = kind t1).

(* What [meet_names] says of one call. *)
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
           answer = SimplifyPort.decl.Or_bottom.Ok (ty, te') ->
           env_reads R te' tenv' ->
           type_reads R ty t ->
           forall n : name,
             Typing_env.mem None tenv n = true ->
             Typing_env.mem None tenv' n = true).
