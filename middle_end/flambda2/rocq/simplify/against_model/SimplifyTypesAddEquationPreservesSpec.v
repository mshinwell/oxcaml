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

(* This file states two theorems that give [equation_keeps]
   (SimplifyTypingEnvContractsSpec.v) of one call of
   [T.Typing_env.add_equation]: wherever the call returns, for every reading
   of the environment given and of the one answered, the second keeps the
   first ([typing_env_kept]). Theorems that add an equation take
   [equation_keeps] as a premise; no contract claims it. README.md explains
   the terms reading, contract, model and Rocq text of Simplify.

   Both theorems assume [add_equation_agrees_with_model] and
   [add_equation_inputs_fit], and that the name and the type have the
   readings [n] and [t]. The first also assumes that the join has the part
   of its contract that is not about values ([join_scoped_envs_keeps]); the
   second takes the model's join, which has that part
   ([model_join_scoped_envs_keeps_outright_statement],
   FlambdaJoinMeetFitsSpec.v). *)

From Stdlib Require Import ZArith Bool List.
From Simplify Require Import Port_monad.
From Simplify.decl Require Flambda2_types Name.
From SimplifyAgainstModel Require Import SimplifyTypingEnvContractsSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar FlambdaTypingEnv
  FlambdaTypingEnvKindedSpec FlambdaMeetEnv FlambdaMeet FlambdaMeetSpec
  FlambdaMeetKeepsSpec FlambdaJoinEnv FlambdaJoinMeet.
Import ListNotations.

(* For every input and output reading on return, [add_equation] in
   FlambdaMeet.v with [join] and the repaired n-way meet gives the output
   from the input at some fuel. The compiler defaults to the binary meet. No
   statement shows this premise of a call of the compiler. *)
Definition add_equation_agrees_with_model (R : readings)
    (join : join_scoped_envs)
    (te : T.Typing_env.t) (nm : Simplify.decl.Name.t) (ty : T.t)
    (n : name) (t : flambda_type) : Prop :=
  if_returns (T.Typing_env.add_equation te nm ty)
    (fun te' =>
       forall tenv tenv' : Typing_env.t,
         env_reads R te tenv ->
         env_reads R te' tenv' ->
         exists fuel : nat,
           Flambda2_types.add_equation join repaired_choices fuel tenv n t
           = Some tenv').

(* For every reading of the environment given, [typing_env_fits] holds of
   it, [t] fits it ([type_fits]) and [n] has the kind of [t] in it: the input
   premises of [typing_env_functions_keep_statement], FlambdaMeetKeepsSpec.v. *)
Definition add_equation_inputs_fit (R : readings) (te : T.Typing_env.t)
    (n : name)
    (t : flambda_type) : Prop :=
  forall tenv : Typing_env.t,
    env_reads R te tenv ->
    typing_env_fits tenv
    /\ type_fits tenv t
    /\ simple_of_kind tenv (simple_of_name n) (kind t).

Definition types_add_equation_preserves_well_formed_statement : Prop :=
  forall (R : readings) (name_of : Simplify.decl.Name.t -> option name)
    (join : join_scoped_envs) (te : T.Typing_env.t)
    (nm : Simplify.decl.Name.t) (ty : T.t) (n : name)
    (t : flambda_type),
    join_scoped_envs_keeps join ->
    name_of nm = Some n ->
    type_reads R ty t ->
    add_equation_inputs_fit R te n t ->
    add_equation_agrees_with_model R join te nm ty n t ->
    equation_keeps R te nm ty.

(* This is the first statement at the model's join, without the premise
   [join_scoped_envs_keeps]. *)
Definition types_add_equation_preserves_well_formed_model_join_statement
    : Prop :=
  forall (R : readings) (name_of : Simplify.decl.Name.t -> option name)
    (join_choices : Join_env.choices) (join_depth : nat) (fuel : fuels)
    (te : T.Typing_env.t) (nm : Simplify.decl.Name.t) (ty : T.t)
    (n : name) (t : flambda_type),
    let join := model_join_scoped_envs join_choices join_depth fuel in
    name_of nm = Some n ->
    type_reads R ty t ->
    add_equation_inputs_fit R te n t ->
    add_equation_agrees_with_model R join te nm ty n t ->
    equation_keeps R te nm ty.
