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


(* This file shows that the hypotheses of the premise [target_good] of
   [joined_exits_admit_statement] (FlambdaModelJoinExitsSpec.v) can hold
   together. [target_good] says that wherever twelve hypotheses on a use of a
   join and on valuations hold, the valuation of the target environment of
   the join has a property. The file is about the model alone, and nothing is
   assumed. The proofs are in FlambdaModelJoinExitsWitnessProofs.v.

   [target_good_run_parts_statement] says that [target_good] is that premise,
   with the twelve hypotheses as [target_good_run]. As in
   FlambdaModelJoinOnRunsSpec.v, a run is the index of a use with a valuation
   of it; no term is run here. [target_good_run_witnessed_statement] gives a
   use and valuations at which the twelve hold. The join is the model's join
   of three uses of a parameter in FlambdaModelTagsJoinInstanceSpec.v. The use
   is the first of the three, at which the parameter holds the immediate 0,
   and the valuations are those of that file. The application is the use
   itself with no argument, the handler has no parameter, and the static
   environment is empty. A valuation has [tags_of_blocks] at a typing
   environment when no name under a [Get_tag] relation holds an immediate. The
   valuation of the target does not have it at the target, so a [target_good]
   that concluded that property would be false of these valuations.

   README.md explains the term model, and says which join and which meet of
   the compiler the model has. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList OxCamlOption.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaContainerTypesSpec
  FlambdaValueSpec FlambdaSemanticsSpec FlambdaClosuresSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaBindingTime FlambdaTypingEnv
  FlambdaTypingEnvSpec FlambdaJoinEnv FlambdaJoinSpec.
From SimplifyAgainstModel Require Import FlambdaModelTagsSpec
  FlambdaModelExitsSpec FlambdaModelJoinExitsSpec
  FlambdaModelTagsJoinInstanceSpec.
Import ListNotations.

(* ======================================================================== *)
(* What [target_good] supposes of a use and of valuations                   *)
(* ======================================================================== *)

(* These are the twelve hypotheses of [target_good]
   (FlambdaModelJoinExitsSpec.v), in their order, on an application, the use
   of the join at the same index, and valuations of the application, of the
   use and of the target. *)
Definition target_good_run {A : Type}
    (good good_use : Typing_env.t -> static_env -> env -> Prop)
    (params : list variable)
    (applications : list (Typing_env.t * list simple))
    (inputs : join_inputs A) (target : Typing_env.t)
    (analysis : Analysis.t A) (index : Index.t)
    (application : Typing_env.t * list simple) (use : Typing_env.t)
    (statics : static_env)
    (valuation valuation' valuation_use valuation'' : env) (vs : list value)
    : Prop :=
  nth_error applications index = Some application
  ∧ use_at inputs index use
  ∧ good (fst application) statics valuation
  ∧ bind_params params vs valuation = Some valuation'
  ∧ agrees_at_use (fst application) params valuation' valuation_use
  ∧ typing_env_satisfied_strictly statics valuation_use use
  ∧ good_use use statics valuation_use
  ∧ typing_env_satisfied_strictly statics valuation'' target
  ∧ agrees_on_known use valuation_use valuation''
  ∧ agrees_on_known (source inputs) valuation_use valuation''
  ∧ definitions_hold (Analysis.definitions_in_joined_envs analysis) index
      valuation_use valuation''
  ∧ definitions_hold (Analysis.canonical_definitions_at_normal_mode analysis)
      index valuation_use valuation''.

(* [target_good] is the premise that the valuation of the target has [good_h]
   wherever the twelve hypotheses of [target_good_run] hold. *)
Definition target_good_run_parts_statement : Prop :=
  ∀ (A : Type)
    (good good_use good_h : Typing_env.t -> static_env -> env -> Prop)
    (params : list variable)
    (applications : list (Typing_env.t * list simple))
    (inputs : join_inputs A) (target : Typing_env.t)
    (analysis : Analysis.t A),
    target_good good good_use good_h params applications inputs target
      analysis
    <-> ∀ (index : Index.t) (application : Typing_env.t * list simple)
          (use : Typing_env.t) (statics : static_env)
          (valuation valuation' valuation_use valuation'' : env)
          (vs : list value),
          target_good_run good good_use params applications inputs target
            analysis index application use statics valuation valuation'
            valuation_use valuation'' vs ->
          good_h target statics valuation''.

(* ======================================================================== *)
(* The two properties                                                       *)
(* ======================================================================== *)

(* The property asked of the valuation of a use: the static environment is
   valid, the valuation has [tags_of_blocks] at the typing environment, and
   [known_in_range] holds of the two environments and the valuation. *)
Definition valid_tags_in_range : Typing_env.t -> static_env -> env -> Prop :=
  fun (tenv : Typing_env.t) (statics : static_env) (valuation : env) =>
    statics_valid statics
    ∧ tags_of_blocks valuation tenv
    ∧ known_in_range tenv statics valuation.

(* This is [valid_tags_in_range] without [tags_of_blocks]. *)
Definition valid_in_range : Typing_env.t -> static_env -> env -> Prop :=
  fun (tenv : Typing_env.t) (statics : static_env) (valuation : env) =>
    statics_valid statics ∧ known_in_range tenv statics valuation.

(* ======================================================================== *)
(* The use and the valuations                                               *)
(* ======================================================================== *)

(* At the use and valuations of the head comment, the twelve hypotheses hold
   with [valid_tags_in_range] as [good] and [good_use], the valuation of the use
   satisfies the source, and that of the target has [valid_in_range] but not
   [tags_of_blocks] at the target. *)
Definition target_good_run_witnessed_statement : Prop :=
  ∃ (use target : Typing_env.t) (analysis : Analysis.t unit),
    tags_instance_joined = Some (target, analysis)
    ∧ target_good_run valid_tags_in_range valid_tags_in_range []
        [(use, [])] tags_instance_inputs target analysis 0%nat (use, []) use
        empty_static_env tags_instance_valuation_of_use
        tags_instance_valuation_of_use tags_instance_valuation_of_use
        tags_instance_valuation_of_target []
    ∧ typing_env_satisfied_strictly empty_static_env
        tags_instance_valuation_of_use (source tags_instance_inputs)
    ∧ valid_in_range target empty_static_env
        tags_instance_valuation_of_target
    ∧ ~ tags_of_blocks tags_instance_valuation_of_target target.
