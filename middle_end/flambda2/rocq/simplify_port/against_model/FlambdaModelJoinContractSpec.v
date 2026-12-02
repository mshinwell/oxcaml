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

(* THE CONTRACT OF A JOIN OF TYPING ENVIRONMENTS, FOR ANY ALGORITHM, AND
   THE ADDENDUM OF THE N-WAY JOIN.

   THIS FILE NAMES THE MODEL ONLY, and no file of Simplify in Rocq. It
   continues against_model/FlambdaModelJoinOnRunsSpec.v and moves to
   the model with it. Its definitions and its statement are those of
   a draft that is not in this tree, whose statement of the join for
   uses that know more than the source is a conjecture and is NOT
   here: that statement is unproved, and nothing here depends on
   it.

   WHY. The units of Simplify about a kept [Let_cont] are to be stated
   over one named contract of the join, not over one algorithm, so that
   they do not change with the choice of the join that is modelled. The
   compiler's default is the BINARY join, of which the model has no
   text; the model's text is of the n-way join. The contract is the
   four parts of [join_guarantees_on] (FlambdaModelJoinOnRunsSpec.v)
   that are of the target only, and that the target admits each use
   ([join_result_admits_uses]); it speaks of no analysis, which the
   binary join does not answer. The two parts of the analysis are an
   addendum of the n-way join ([join_analysis_addendum]).
   [join_guarantees_on] is the two together
   ([join_guarantees_on_is_contract_and_addendum_statement]).

   "ADMITS EACH USE" IS STRICT: a valuation that satisfies the use and
   the source strictly, on a run of the property, extends to one that
   satisfies the TARGET STRICTLY and agrees with it on what the use and
   the source know (the same value, or none in both). No name is
   exempt. Valuations are partial: a variable of the target that
   neither the use nor the source knows may be left without a value.

   The proof is in FlambdaModelJoinContractProofs.v.

   WHICH JOIN AND WHICH MEET are meant in this file: README.md of this
   folder, at those words. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList OxCamlOption.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaSemanticsSpec.
From OxCamlFlambda2Types Require Import FlambdaTypingEnv
  FlambdaTypingEnvSpec FlambdaTypingEnvInvariantSpec FlambdaJoinEnv
  FlambdaJoinSpec.
From SimplifyPortAgainstModel Require Import FlambdaModelJoinOnRunsSpec.

(* ======================================================================== *)
(* The contract, for any algorithm, and the addendum of the n-way join      *)
(* ======================================================================== *)

(* The target admits a use, for the valuations that have a property:
   the conclusion of [join_admits_use_on] (FlambdaJoinSpec.v) without
   the definitions of the analysis. Strict on both sides. *)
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

(* THE CONTRACT. The target is well formed and has no bottom type, it
   keeps the source, what it brings in is as [join_introduces] says,
   and it admits each use for the runs of the property. *)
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

(* THE ADDENDUM OF THE N-WAY JOIN: what its analysis speaks of, and the
   admission of each use with the definitions of the analysis. *)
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
