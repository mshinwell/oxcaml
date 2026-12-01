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

(* WHAT AN EQUATION KEEPS, OF AN EQUATION THAT ANSWERS AS THE MODEL'S.

   [equation_keeps] (SimplifyTypingEnvContractsSpec.v) is a premise of
   the theorems that add an equation: the environment that
   [T.Typing_env.add_equation] answers keeps the one given, for every
   reading of the two. No field claims it.

   Here it is shown of one call, from one premise that stays assumed:
   THE CALL ANSWERS AS THE MODEL'S. Wherever it returns, for every
   reading of the environment given and of the environment answered,
   the model's [add_equation] (rocq/types/meet/FlambdaMeet.v, module
   [Flambda2_types]), of the repaired meet and of a join [join], at some
   fuel, answers that reading of what was answered. The name and the
   type are read as [n] and [t]. The model proves that its
   [add_equation] keeps ([typing_env_functions_keep_statement],
   rocq/types/meet/FlambdaMeetKeepsSpec.v) where the environment fits,
   the type fits it and the name is of the kind of the type there
   ([add_equation_inputs_fit], of every reading of the environment given). The
   join is asked the half of its contract that is not about values
   ([join_scoped_envs_keeps]), which the model's join has
   (rocq/types/join/FlambdaJoinMeetFitsSpec.v,
   [model_join_scoped_envs_keeps_outright_statement]): so the second
   statement has no premise on the join.

   NOT SHOWN: that the compiler's [add_equation] answers as the
   model's. The model has a text of the n-way meet only, and the
   compiler runs the binary one by default (the head of
   SimplifyTypingEnvContractsSpec.v, WHICH MEET). *)

From Stdlib Require Import ZArith Bool List.
From SimplifyPort Require Import Port_monad.
From SimplifyPort.decl Require Flambda2_types Name.
From SimplifyPortAgainstModel Require Import SimplifyTypingEnvContractsSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar FlambdaTypingEnv
  FlambdaTypingEnvKindedSpec FlambdaMeetEnv FlambdaMeet FlambdaMeetSpec
  FlambdaMeetKeepsSpec FlambdaJoinEnv FlambdaJoinMeet.
Import ListNotations.

(* THE PREMISE THAT STAYS ASSUMED: the call answers as the model's. *)
Definition add_equation_agrees_with_model (R : readings)
    (join : join_scoped_envs)
    (te : T.Typing_env.t) (nm : SimplifyPort.decl.Name.t) (ty : T.t)
    (n : name) (t : flambda_type) : Prop :=
  if_returns (T.Typing_env.add_equation te nm ty)
    (fun te' =>
       forall tenv tenv' : Typing_env.t,
         env_reads R te tenv ->
         env_reads R te' tenv' ->
         exists fuel : nat,
           Flambda2_types.add_equation join repaired_choices fuel tenv n t
           = Some tenv').

(* What the model asks of the inputs, of every reading of the
   environment given. *)
Definition add_equation_inputs_fit (R : readings) (te : T.Typing_env.t)
    (n : name)
    (t : flambda_type) : Prop :=
  forall tenv : Typing_env.t,
    env_reads R te tenv ->
    typing_env_fits tenv
    /\ type_fits tenv t
    /\ simple_of_kind tenv (simple_of_name n) (kind t).

Definition types_add_equation_preserves_well_formed_statement : Prop :=
  forall (R : readings) (name_of : SimplifyPort.decl.Name.t -> option name)
    (join : join_scoped_envs) (te : T.Typing_env.t)
    (nm : SimplifyPort.decl.Name.t) (ty : T.t) (n : name)
    (t : flambda_type),
    join_scoped_envs_keeps join ->
    name_of nm = Some n ->
    type_reads R ty t ->
    add_equation_inputs_fit R te n t ->
    add_equation_agrees_with_model R join te nm ty n t ->
    equation_keeps R te nm ty.

(* The same with the model's join: no premise on the join. *)
Definition types_add_equation_preserves_well_formed_model_join_statement
    : Prop :=
  forall (R : readings) (name_of : SimplifyPort.decl.Name.t -> option name)
    (join_choices : Join_env.choices) (join_depth : nat) (fuel : fuels)
    (te : T.Typing_env.t) (nm : SimplifyPort.decl.Name.t) (ty : T.t)
    (n : name) (t : flambda_type),
    let join := model_join_scoped_envs join_choices join_depth fuel in
    name_of nm = Some n ->
    type_reads R ty t ->
    add_equation_inputs_fit R te n t ->
    add_equation_agrees_with_model R join te nm ty n t ->
    equation_keeps R te nm ty.
