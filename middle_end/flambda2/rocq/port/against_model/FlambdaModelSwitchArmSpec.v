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


(* This file holds two lemmas of the model about an arm of a [Switch] and
   the meet. README.md explains the terms model and starts. For each arm,
   Simplify meets the type that the typing environment gives the scrutinee
   at the normal name mode, the alias type of its canonical element, with
   the type of the arm's number, [this_naked_immediate]. Both lemmas assume
   that the scrutinee may occur in terms and that the lookup of its type
   succeeds.

   - [switch_arm_meet_inputs_statement]: if [typing_env_fits] holds of the
     environment and the scrutinee is of the kind of naked immediates, the
     two types are well-formed inputs of a meet ([meet_inputs_well_formed],
     FlambdaMeetSpec.v).
   - [switch_arm_value_statement]: from a start under the environment where
     the scrutinee has the naked immediate [d], that value has both types
     under the valuation of the start.

   The lemmas give premises of the statements about the meet's answer:
   [arm_not_taken] where it answers bottom, and [arm_starts] where it
   answers an environment (FlambdaModelExitsSpec.v).

   The proofs are in FlambdaModelSwitchArmProofs.v. This file follows no
   file of the compiler. *)

From Stdlib Require Import ZArith List.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaValueSpec FlambdaSemanticsSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaBindingTime FlambdaTypingEnv
  FlambdaTypingEnvKindedSpec FlambdaMeetSpec.
From SimplifyAgainstModel Require Import FlambdaModelExitsSpec.

(* The type [ty] that [tenv] gives the scrutinee and the type of [d] are
   inputs of a meet. *)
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

(* From a start where the scrutinee has the value [d], [d] has both types
   under the valuation of the start. *)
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
