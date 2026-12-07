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


(* The theorem here, [target_valued_in_range_statement], is about the
   model alone: it names no join and no file of Simplify. Its proof is in
   FlambdaModelJoinTargetRangeProofs.v. README.md explains the terms model
   and in range, and which join and which meet this file means.

   A successful join returns a target environment and an analysis. An
   environment knows a variable if it binds it, regardless of name mode
   ([knows]). Given a valuation that strictly satisfies a use and the
   source, [join_admits_use] gives one that strictly satisfies the target.
   The exit rules need a value in range for every variable the target knows
   (the valuation clause of [known_in_range], FlambdaModelExitsSpec.v).

   The theorem gives this range property for a supplied second valuation.
   The use must know every variable the source knows. Every variable the
   target knows must be known to the source or defined in the analysis.
   The theorem assumes [analysis_describes_uses] from [join_guarantees].
   Every definition of a variable unknown to the source must have a simple
   at this use ([kept_defined_at], FlambdaJoinInTermsSpec.v). When
   [kept_defined_at_uses_b] is true, this holds at each non-bottom use.
   Every constant that any definition gives at this use must be in range.
   The first valuation must give a value in range to every variable the use
   knows. The second must agree with the first on the variables the source
   knows. If a definition's simple at this use has a value in the first
   valuation, the second must give that value to the defined variable
   ([agrees_on_known], [definitions_hold]). *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaContainerTypesSpec
  FlambdaValueSpec FlambdaSemanticsSpec FlambdaPrimitiveSpec.
From OxCamlFlambda2 Require Import FlambdaPrimitiveLawsSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar FlambdaTypingEnv
  FlambdaJoinEnv FlambdaJoinSpec FlambdaJoinInTermsSpec.
Import ListNotations.

(* The valuation gives a value in range to every variable that [tenv]
   knows. *)
Definition valued_in_range (tenv : Typing_env.t) (valuation : env) : Prop :=
  ∀ x : variable,
    knows tenv x ->
    ∃ v : value, lookup x valuation = Some v ∧ value_in_range v = true.

(* Every constant that a definition has at the use of index [index] is in
   range. *)
Definition constants_of_definitions_in_range
    (definitions : finite_map (Simples_in_joined_envs.t * flambda_kind))
    (index : Index.t) : Prop :=
  ∀ (x : variable) (simples : Simples_in_joined_envs.t) (kind : flambda_kind)
    (c : const),
    lookup x definitions = Some (simples, kind) ->
    Simples_in_joined_envs.find index simples = Some (Const c) ->
    const_in_range c = true.

(* After [use_at], the premises are those of the head comment, in that
   order. [valuation] is the valuation of the use and [valuation'] the
   second valuation. *)
Definition target_valued_in_range_statement : Prop :=
  ∀ (A : Type) (inputs : join_inputs A) (target : Typing_env.t)
    (analysis : Analysis.t A) (index : Index.t) (use : Typing_env.t)
    (valuation valuation' : env),
    use_at inputs index use ->
    (∀ x : variable, knows (source inputs) x -> knows use x) ->
    (* CR-someday mshinwell: This premise excludes joins that bring a
       variable from a use into the target under its own name when the
       source does not know it and the analysis has no definition for it.
       The chosen target in [use_witness_not_in_range_statement] has such
       a variable (FlambdaModelJoinInRangeUseWitnessSpec.v). *)
    (∀ x : variable,
       knows target x ->
       knows (source inputs) x
       ∨ is_bound x (Analysis.definitions_in_joined_envs analysis) = true) ->
    analysis_describes_uses inputs target analysis ->
    kept_defined_at inputs analysis index ->
    constants_of_definitions_in_range
      (Analysis.definitions_in_joined_envs analysis) index ->
    valued_in_range use valuation ->
    agrees_on_known (source inputs) valuation valuation' ->
    definitions_hold (Analysis.definitions_in_joined_envs analysis) index
      valuation valuation' ->
    valued_in_range target valuation'.
