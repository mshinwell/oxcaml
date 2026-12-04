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

(* The theorem here, proved in SimplifyTypesAddEquationSoundProofs.v, is about
   one call of [T.Typing_env.add_equation] on inputs that satisfy
   [equation_asked] (SimplifyTypingEnvContractsSpec.v): the environment, the
   name and the type have the readings [tenv], [n] and [t], [typing_env_fits]
   holds of [tenv] and [type_fits] of [t] in [tenv]. README.md explains the
   terms reading, contract and model.

   It assumes [add_equation_agrees_with_model]
   (SimplifyTypesAddEquationPreservesSpec.v). If the call returns, then for
   each pair of readings of the input and returned environments there is a
   fuel at which the model's [add_equation], using the repaired meet and
   [join], takes the input reading to the returned reading. It assumes that
   [join] satisfies [join_scoped_envs_sound], which the model's own join does
   not ([model_join_scoped_envs_not_sound_statement]).

   For that call it concludes the part of the contract [equation_ok] that
   concerns values, without its premises on tags.
   Fix a valid static environment and a reading of the returned environment.
   If a valuation strictly satisfies [tenv] and gives [n] a value of [t],
   some valuation strictly satisfies the returned reading and agrees with
   the input valuation on every variable that [tenv] binds ([extended_from]).
   The proof uses the model's [add_equation_sound]
   ([typing_env_functions_of_meet_to_prove_statement]). *)

From Stdlib Require Import ZArith Bool List.
From Simplify Require Import Port_monad.
From Simplify.decl Require Flambda2_types Name.
From SimplifyAgainstModel Require Import SimplifyTypingEnvContractsSpec
  SimplifyTypesAddEquationPreservesSpec.
From OxCamlFlambda2 Require Import FlambdaSemanticsSpec FlambdaClosuresSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaTypingEnv FlambdaTypingEnvSpec
  FlambdaMeetSpec.
Import ListNotations.

(* The conclusion is the part of [equation_ok] that concerns values. *)
Definition types_add_equation_sound_statement : Prop :=
  forall (R : readings) (name_of : Simplify.decl.Name.t -> option name)
    (join : join_scoped_envs) (te : T.Typing_env.t)
    (nm : Simplify.decl.Name.t) (ty : T.t) (tenv : Typing_env.t)
    (n : name) (t : flambda_type),
    join_scoped_envs_sound join ->
    equation_asked R name_of te nm ty tenv n t ->
    add_equation_agrees_with_model R join te nm ty n t ->
    (* CR-someday mshinwell: The conclusion leaves out the last clause of
       [equation_ok], [tags_of_blocks] of the valuation and the environment
       answered; no theorem of the model gives it. *)
    if_returns (T.Typing_env.add_equation te nm ty)
      (fun te' =>
         forall tenv' : Typing_env.t,
           env_reads R te' tenv' ->
           forall (statics : static_env) (valuation : env) (v : value),
             statics_valid statics ->
             typing_env_satisfied_strictly statics valuation tenv ->
             value_of_name valuation n = Some v ->
             type_satisfied statics valuation v t ->
             exists valuation' : env,
               extended_from tenv valuation valuation'
               /\ typing_env_satisfied_strictly statics valuation' tenv').
