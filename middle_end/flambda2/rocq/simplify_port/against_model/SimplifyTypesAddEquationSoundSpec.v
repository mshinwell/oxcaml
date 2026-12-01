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

(* WHAT AN EQUATION THAT ANSWERS AS THE MODEL'S GIVES OF VALUES.

   Of ONE CALL of [T.Typing_env.add_equation] on inputs that the claims
   of an equation speak of ([equation_asked],
   SimplifyTypingEnvContractsSpec.v), from one premise that stays
   assumed: THAT CALL ANSWERS AS THE MODEL'S
   ([add_equation_agrees_with_model],
   SimplifyTypesAddEquationPreservesSpec.v: the model's [add_equation]
   of the repaired meet and of a join [join]). PER CALL, not of every
   call as the field is: the premise is known false at some calls (the
   head of SimplifyTypesMeetSoundSpec.v), and a premise of every call
   would then give nothing at any.
   The join is asked its contract ([join_scoped_envs_sound]), which the
   model's own join has NOT (rocq/types/join/FlambdaJoinRepairSpec.v,
   [model_join_scoped_envs_not_sound_statement]).

   Given that: the part of the field [equation_ok] that is of values, of
   that call,
   under fewer premises (no premise on a tag), by [add_equation_sound]
   (rocq/types/meet/FlambdaMeetClosuresSpec.v,
   [typing_env_functions_of_meet_to_prove_statement]). NOT its last
   clause ([tags_of_blocks] of the environment answered), which is of
   the same valuation and stays assumed.
   THE CLAUSE ON TAGS IS NOT COVERED: NO THEOREM OF THE MODEL GIVES IT. *)

From Stdlib Require Import ZArith Bool List.
From SimplifyPort Require Import Port_monad.
From SimplifyPort.decl Require Flambda2_types Name.
From SimplifyPortAgainstModel Require Import SimplifyTypingEnvContractsSpec
  SimplifyTypesAddEquationPreservesSpec.
From OxCamlFlambda2 Require Import FlambdaSemanticsSpec FlambdaClosuresSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaTypingEnv FlambdaTypingEnvSpec
  FlambdaMeetSpec.
Import ListNotations.

(* The part of [equation_ok] that is of values, of one call. *)
Definition types_add_equation_sound_statement : Prop :=
  forall (R : readings) (name_of : SimplifyPort.decl.Name.t -> option name)
    (join : join_scoped_envs) (te : T.Typing_env.t)
    (nm : SimplifyPort.decl.Name.t) (ty : T.t) (tenv : Typing_env.t)
    (n : name) (t : flambda_type),
    join_scoped_envs_sound join ->
    equation_asked R name_of te nm ty tenv n t ->
    add_equation_agrees_with_model R join te nm ty n t ->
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
