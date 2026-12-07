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

(* This file defines the contract of a join of typing environments, for
   any algorithm, and the addendum of the n-way join; it names the model
   only. The statements about a kept [Let_cont] are meant to use this
   contract, so that they do not change with the join that is modelled.
   The compiler's default is the binary join, of which the model has no
   text; the model's text is of the n-way join.

   The contract [join_result_admits_uses] includes the four conditions of
   [join_guarantees_on] (FlambdaModelJoinOnRunsSpec.v) that do not refer
   to the analysis. It also requires the target to allow each use: for
   every valuation that strictly satisfies the use and the source and has
   the given run property, some valuation strictly satisfies the target
   and agrees with the first on every variable known to the use or the
   source. The binary join answers no analysis, so the two parts about
   the analysis stand apart, in [join_analysis_addendum].
   The statement [join_guarantees_on_is_contract_and_addendum_statement] says
   that [join_guarantees_on] is the two together. The proof is in
   FlambdaModelJoinContractProofs.v.

   README.md of this folder explains the term model. Its section headed
   "WHICH JOIN AND WHICH MEET" says which join and which meet are meant
   here. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList OxCamlOption.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaSemanticsSpec.
From OxCamlFlambda2Types Require Import FlambdaTypingEnv
  FlambdaTypingEnvSpec FlambdaTypingEnvInvariantSpec FlambdaJoinEnv
  FlambdaJoinSpec.
From SimplifyAgainstModel Require Import FlambdaModelJoinOnRunsSpec.

(* ======================================================================== *)
(* The contract, for any algorithm, and the addendum of the n-way join      *)
(* ======================================================================== *)

(* The target admits a use, for the valuations that have the property
   [run]: the conclusion of [join_admits_use_on] (FlambdaJoinSpec.v)
   without the definitions of the analysis. *)
Definition join_admits_use_target (run : static_env -> env -> Prop)
    (source use target : Typing_env.t) : Prop :=
  ∀ (statics : static_env) (valuation : env),
    typing_env_satisfied_strictly statics valuation use ->
    typing_env_satisfied_strictly statics valuation source ->
    run statics valuation ->
    ∃ valuation' : env,
      typing_env_satisfied_strictly statics valuation' target
      ∧ agrees_on_known use valuation valuation'
      ∧ agrees_on_known source valuation valuation'.

(* The contract: the target is well formed, [no_bottom_types] holds of
   it, [join_keeps_source] holds of the source and it, [join_introduces]
   holds, and the target admits each use for the runs of [run]. *)
Definition join_result_admits_uses {A : Type}
    (run : Index.t -> Typing_env.t -> static_env -> env -> Prop)
    (typing_env_well_formed : Typing_env.t -> Prop) (avoid : list variable)
    (inputs : join_inputs A) (target : Typing_env.t) : Prop :=
  typing_env_well_formed target
  ∧ no_bottom_types target
  ∧ join_keeps_source (source inputs) target
  ∧ join_introduces avoid inputs target
  ∧ (∀ (index : Index.t) (use : Typing_env.t),
       use_at inputs index use ->
       join_admits_use_target (run index use) (source inputs) use target).

(* The addendum of the n-way join: the analysis describes the uses, and
   the target admits each use with the definitions of the analysis. *)
Definition join_analysis_addendum {A : Type}
    (run : Index.t -> Typing_env.t -> static_env -> env -> Prop)
    (inputs : join_inputs A) (target : Typing_env.t)
    (analysis : Analysis.t A) : Prop :=
  analysis_describes_uses inputs target analysis
  ∧ (∀ (index : Index.t) (use : Typing_env.t),
       use_at inputs index use ->
       join_admits_use_on (run index use) (source inputs) use target
         (Analysis.definitions_in_joined_envs analysis)
         (Analysis.canonical_definitions_at_normal_mode analysis) index).

(* [join_guarantees_on] is the contract with the addendum. *)
Definition join_guarantees_on_is_contract_and_addendum_statement : Prop :=
  ∀ (A : Type) (run : Index.t -> Typing_env.t -> static_env -> env -> Prop)
    (typing_env_well_formed : Typing_env.t -> Prop) (avoid : list variable)
    (inputs : join_inputs A) (target : Typing_env.t)
    (analysis : Analysis.t A),
    join_guarantees_on run typing_env_well_formed avoid inputs target analysis
    <-> join_result_admits_uses run typing_env_well_formed avoid inputs target
        ∧ join_analysis_addendum run inputs target analysis.
