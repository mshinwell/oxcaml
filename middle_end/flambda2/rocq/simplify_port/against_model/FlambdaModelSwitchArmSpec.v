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


(* THE ARM OF A [Switch] AND THE MEET: what the meet of the type of the
   scrutinee with the type of the number of an arm is given, from the
   environment's answer for the scrutinee. A lemma of the model. This
   file names the model only; it moves to the model's folder later. It
   is to be reviewed: the two statements.

   Simplify meets, for each arm of a [Switch], the type that the
   environment answers for the scrutinee at the normal name mode (the
   alias type of its canonical element) with the type of the number of
   the arm ([this_naked_immediate]). What a contract of a meet asks of
   its inputs (FlambdaMeetSpec.meet_inputs_well_formed), and what it
   speaks of (a value of both types under a valuation that satisfies
   the environment):
   - [switch_arm_meet_inputs_statement]: the two types are inputs of a
     meet, where the environment fits and the scrutinee may occur in
     terms at the kind of the naked immediates;
   - [switch_arm_value_statement]: from a start under the environment
     where the scrutinee is the naked immediate [d], that value has
     both types under the valuation of the start.
   With a contract of the meet, a meet that answers bottom then says
   that the arm is not taken (FlambdaModelExitsSpec.arm_not_taken), and
   one that answers an environment says where a run of the arm starts
   (arm_starts).

   The proofs are in FlambdaModelSwitchArmProofs.v, which needs no
   review.

   This file follows no file of the compiler. *)

From Stdlib Require Import ZArith List.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaValueSpec FlambdaSemanticsSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaBindingTime FlambdaTypingEnv
  FlambdaTypingEnvKindedSpec FlambdaMeetSpec.
From SimplifyPortAgainstModel Require Import FlambdaModelExitsSpec.

(* The two types are inputs of a meet. *)
Definition switch_arm_meet_inputs_statement : Prop :=
  forall (tenv : Typing_env.t) (scrutinee canonical : simple)
    (ty : flambda_type) (d : Z),
    typing_env_fits tenv ->
    Typing_env.mem_simple (Some Name_mode.normal) tenv scrutinee = true ->
    simple_of_kind tenv scrutinee (Naked_number Kind_naked_immediate) ->
    Typing_env.type_simple_in_term_exn tenv (Some Name_mode.normal)
      scrutinee
    = Some (Some (ty, canonical)) ->
    meet_inputs_well_formed tenv ty (this_naked_immediate d).

(* From a start where the scrutinee is [d], the value [d] has both
   types under the valuation of the start. *)
Definition switch_arm_value_statement : Prop :=
  forall (good : Typing_env.t -> static_env -> env -> Prop)
    (tenv : Typing_env.t) (scrutinee canonical : simple)
    (ty : flambda_type) (statics : static_env) (vars valuation : env)
    (d : Z),
    Typing_env.mem_simple (Some Name_mode.normal) tenv scrutinee = true ->
    Typing_env.type_simple_in_term_exn tenv (Some Name_mode.normal)
      scrutinee
    = Some (Some (ty, canonical)) ->
    starts good tenv statics vars valuation ->
    eval_simple vars scrutinee = Some (Value_const (Naked_immediate d)) ->
    type_satisfied statics valuation (Value_const (Naked_immediate d)) ty
    /\ type_satisfied statics valuation (Value_const (Naked_immediate d))
         (this_naked_immediate d).
