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

(* The theorem here, proved in FlambdaModelJoinTargetRangeUseProofs.v, is
   about the model only and names no join. README.md explains the terms
   model and in range, and which join and which meet this folder means.

   An environment knows a variable when it binds it ([knows],
   FlambdaJoinSpec.v). A join brings a variable in when the target knows
   it, the source does not, and the analysis has no definition for it.
   The theorem concludes that a second valuation gives a value in range
   to every variable that the target knows, at a use environment that
   knows the variables brought in. It is
   [target_valued_in_range_statement] (FlambdaModelJoinTargetRangeSpec.v)
   with two premises changed. A variable that the target knows may also
   be one that this use knows. The second valuation must agree with the
   valuation of the use on what the use knows, not just on what the
   source knows; since the use knows every variable that the source
   knows, this asks more.

   [analysis_describes_uses] is part of [join_guarantees]. If
   [kept_defined_at_uses_b] is true, [kept_defined_at] holds at each use
   that is not bottom. The conclusion of [join_admits_use]
   (FlambdaJoinSpec.v) gives [agrees_on_known] and [definitions_hold].
   A closed instance, whose target is chosen and knows a variable brought
   in, has the premise on what the target knows at every use that is not
   bottom ([in_range_use_witnessed_statement],
   FlambdaModelJoinInRangeUseWitnessSpec.v). *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaContainerTypesSpec
  FlambdaValueSpec FlambdaSemanticsSpec FlambdaPrimitiveSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar FlambdaTypingEnv
  FlambdaJoinEnv FlambdaJoinSpec FlambdaJoinInTermsSpec.
From SimplifyAgainstModel Require Import
  FlambdaModelJoinTargetRangeSpec.
Import ListNotations.

(* [valuation'] gives a value in range to every variable that [target]
   knows. *)
Definition target_valued_in_range_at_use_statement : Prop :=
  ∀ (A : Type) (inputs : join_inputs A) (target : Typing_env.t)
    (analysis : Analysis.t A) (index : Index.t) (use : Typing_env.t)
    (valuation valuation' : env),
    use_at inputs index use ->
    (∀ x : variable, knows (source inputs) x -> knows use x) ->
    (* CR-someday mshinwell: This premise leaves out a use that does not
       know some variable that the join brings in, as at a join that
       brings in a variable that only some of its uses know. *)
    (∀ x : variable,
       knows target x ->
       knows (source inputs) x
       ∨ knows use x
       ∨ is_bound x (Analysis.definitions_in_joined_envs analysis) = true) ->
    analysis_describes_uses inputs target analysis ->
    kept_defined_at inputs analysis index ->
    constants_of_definitions_in_range
      (Analysis.definitions_in_joined_envs analysis) index ->
    valued_in_range use valuation ->
    agrees_on_known use valuation valuation' ->
    definitions_hold (Analysis.definitions_in_joined_envs analysis) index
      valuation valuation' ->
    valued_in_range target valuation'.
