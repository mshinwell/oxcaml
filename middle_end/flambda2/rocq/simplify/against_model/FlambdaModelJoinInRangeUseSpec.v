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

(* This file states a rule for the exits of a body at a join, for valuations
   in range, where the join brings into its target a variable that the uses
   know. Both statements are about the model alone. README.md explains the
   terms model and contract, and says which join is meant. The proofs are in
   FlambdaModelJoinInRangeUseProofs.v.

   The rule of FlambdaModelJoinInRangeSpec.v takes [answer_in_range], which
   does not hold where the join brings into its target, under its own name, a
   variable that the uses know, that the source does not know and that has no
   definition in the analysis. The premise [answer_in_range_at_uses] asks
   less. The file states two theorems:
   - [in_range_gives_at_uses_statement]: [answer_in_range] gives
     [answer_in_range_at_uses];
   - [joined_in_range_use_admit_statement]: the rule of
     FlambdaModelJoinInRangeSpec.v with [answer_in_range_at_uses] in the
     place of [answer_in_range]. Its conclusion, [exits_admit], and its other
     premises, including the contract of the join ([join_guarantees_on]), are
     those of that rule. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList OxCamlOption.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaContainerTypesSpec
  FlambdaValueSpec FlambdaSemanticsSpec FlambdaClosuresSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaBindingTime FlambdaTypingEnv
  FlambdaTypingEnvSpec FlambdaTypingEnvInvariantSpec FlambdaJoinEnv
  FlambdaJoinSpec FlambdaJoinInTermsSpec.
From SimplifyAgainstModel Require Import FlambdaModelExitsSpec
  FlambdaModelJoinOnRunsSpec FlambdaModelJoinExitsSpec
  FlambdaModelJoinTargetRangeSpec FlambdaModelJoinInRangeSpec.
Import ListNotations.

(* ======================================================================== *)
(* The definition                                                           *)
(* ======================================================================== *)

(* The analysis describes all the uses. At each use that is not bottom, the
   conditions of [answer_in_range] on a use hold, and every variable that the
   target knows is known to the source or to the use, or has a definition in
   the analysis. *)
Definition answer_in_range_at_uses {A : Type} (inputs : join_inputs A)
    (target : Typing_env.t) (analysis : Analysis.t A) : Prop :=
  analysis_describes_uses inputs target analysis
  ∧ ∀ (index : Index.t) (use : Typing_env.t),
      use_at inputs index use ->
      Typing_env.is_bottom use = false ->
      (∀ x : variable, knows (source inputs) x -> knows use x)
      (* CR-someday mshinwell: This conjunct leaves out a join whose target
         knows a variable that the source does not know, that has no
         definition in the analysis and that some use that is not bottom
         does not know. *)
      ∧ (∀ x : variable,
           knows target x ->
           knows (source inputs) x
           ∨ knows use x
           ∨ is_bound x (Analysis.definitions_in_joined_envs analysis)
             = true)
      ∧ kept_defined_at inputs analysis index
      ∧ constants_of_definitions_in_range
          (Analysis.definitions_in_joined_envs analysis) index.

(* ======================================================================== *)
(* The statements                                                           *)
(* ======================================================================== *)

(* [answer_in_range] gives [answer_in_range_at_uses], so the second theorem
   applies wherever the rule of FlambdaModelJoinInRangeSpec.v applies. *)
Definition in_range_gives_at_uses_statement : Prop :=
  ∀ (A : Type) (inputs : join_inputs A) (target : Typing_env.t)
    (analysis : Analysis.t A),
    answer_in_range inputs target analysis ->
    answer_in_range_at_uses inputs target analysis.

(* The rule of FlambdaModelJoinInRangeSpec.v, with [answer_in_range_at_uses]
   in the place of [answer_in_range]. *)
Definition joined_in_range_use_admit_statement : Prop :=
  ∀ (good good_use extra : Typing_env.t -> static_env -> env -> Prop)
    (A : Type) (avoid : list variable) (tenv : Typing_env.t)
    (k : continuation) (params : list variable)
    (metadata : handler_metadata) (body : expr)
    (applications : list (Typing_env.t * list simple))
    (inputs : join_inputs A) (target : Typing_env.t)
    (analysis : Analysis.t A),
    (∀ (use : Typing_env.t) (statics : static_env) (valuation : env),
       good_use use statics valuation ->
       statics_valid statics ∧ known_in_range use statics valuation) ->
    (∀ vars : env,
       exits_shown (within good tenv vars) tenv body k metadata
         applications) ->
    source_shown tenv params metadata (source inputs) ->
    source_known params applications (source inputs) ->
    uses_shown good good_use params metadata applications inputs ->
    join_guarantees_on
      (fun (_ : Index.t) (use : Typing_env.t) => run_with_values use)
      typing_env_invariant avoid inputs target analysis ->
    answer_in_range_at_uses inputs target analysis ->
    target_good good good_use extra params applications inputs target
      analysis ->
    exits_admit good (valid_in_range_with extra) tenv body k params metadata
      target.
