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

(* A join that has the contract of a join and no analysis, at the
   exits of any body: the exits of a term by a continuation give its
   handler the target of the join.

   THIS FILE NAMES THE MODEL ONLY, and no file of Simplify in Rocq. It
   continues against_model/FlambdaModelJoinExitsSpec.v and
   FlambdaModelJoinContractSpec.v, and moves to the model with them.

   This file is to be reviewed: the one definition and the five
   statements.

   WHY. [joined_exits_admit_statement] (FlambdaModelJoinExitsSpec.v)
   has two premises that name an analysis of the join:
   [join_guarantees_on] and [target_good]. By
   FlambdaModelJoinContractSpec.v, [join_guarantees_on] is the
   contract of a join, for any algorithm ([join_result_admits_uses]),
   and an addendum on the analysis that the n-way join answers. The
   compiler's default is the BINARY join, which answers no analysis.
   Here the conclusion of [joined_exits_admit_statement] is stated
   for a join of which the contract alone is had.

   WHICH JOIN. Nothing here is of one algorithm: the join is a
   premise, in the contract's form. Of the compiler's joins the
   contract is PROVED FOR THE N-WAY JOIN (the theorem
   [types_join_contract_sound] of against_model/, under its
   premises); THE BINARY JOIN, WHICH IS THE DEFAULT, IS NOT
   MODELLED.

   WHAT IS RESTATED FROM FlambdaModelJoinExitsSpec.v, AND EVERY CHANGE
   MADE.
   1. [join_result_admits_at_source_statement] is
      [join_guarantees_on_at_source_statement] with
      [join_result_admits_uses] in the place of [join_guarantees_on]
      and no analysis. Its conclusion is that one's without the two
      last parts ([definitions_hold] of the two maps of the
      analysis).
   2. [target_good_of_contract] is [target_good] without its two last
      premises ([definitions_hold] of the two maps of the analysis),
      and of no analysis. IT ASKS MORE OF [good_h] THAN [target_good]
      DOES: the property is to hold of every valuation that satisfies
      the target and agrees with the valuation of the use on what the
      use and the source know, also of one of which the definitions
      of an analysis do not hold.
      [target_good_of_contract_gives_statement]: it gives
      [target_good], of every analysis. The reverse is not stated.
   3. [contract_exits_admit_statement] is
      [joined_exits_admit_statement] with [join_result_admits_uses]
      and [target_good_of_contract] in the places of
      [join_guarantees_on] and [target_good]. The five other premises
      and the conclusion are those, word for word.
   4. [target_good_of_contract_always_statement] and
      [within_target_good_of_contract_statement] are
      [target_good_always_statement] and
      [within_target_good_statement] for [target_good_of_contract].

   HOW THE TWO STAND. [joined_exits_admit] and [contract_exits_admit]
   are side by side; neither is proved from the other here. A join
   that has [join_guarantees_on] has the contract
   (FlambdaModelJoinContractSpec.v), and [contract_exits_admit] then
   applies where [target_good_of_contract] holds. Where only
   [target_good] holds (a [good_h] that is had from the definitions
   of the analysis), [joined_exits_admit] is the one that applies.

   WHAT THIS GIVES, AND WHAT IT DOES NOT: as the head of
   FlambdaModelJoinExitsSpec.v says of its statements. They are true
   with the runs and the properties [good] as parameters. NOT GIVEN,
   of the valuation of the target: any property but that it satisfies
   the target and agrees with the valuation of the use on what the
   use and the source know. Any other is the premise
   [target_good_of_contract], which the model shows of the property
   that every valuation has and carries through [within].

   The proofs are in FlambdaModelJoinContractExitsProofs.v.

   WHICH JOIN AND WHICH MEET are meant in this file: README.md of this
   folder, at those words. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList OxCamlOption.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaMapSpec FlambdaValueSpec FlambdaSemanticsSpec FlambdaExitWorldSpec
  FlambdaBindersSpec FlambdaRunUnderSpec FlambdaClosuresSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaBindingTime FlambdaTypingEnv
  FlambdaTypingEnvSpec FlambdaTypingEnvInvariantSpec
  FlambdaTypingEnvRefinementSpec FlambdaJoinEnv FlambdaJoinSpec
  FlambdaJoinInTermsSpec FlambdaSimplifyHandlersSpec FlambdaSimplifyPassSpec.
From SimplifyPortAgainstModel Require Import FlambdaModelJoinOnRunsSpec
  FlambdaModelExitsSpec FlambdaModelJoinExitsSpec FlambdaModelJoinContractSpec.
Import ListNotations.

Local Open Scope Z_scope.

(* ======================================================================== *)
(* The contract in the machine, at the variables of the source              *)
(* ======================================================================== *)

(* [join_guarantees_on_at_source_statement]
   (FlambdaModelJoinExitsSpec.v) for the contract alone
   ([join_result_admits_uses], FlambdaModelJoinContractSpec.v): the
   same premises, with the contract in the place of
   [join_guarantees_on]; the same conclusion, WITHOUT its two last
   parts, on the definitions of an analysis. *)
Definition join_result_admits_at_source_statement : Prop :=
  ∀ (run : Index.t -> Typing_env.t -> static_env -> env -> Prop)
    (typing_env_well_formed : Typing_env.t -> Prop) (A : Type)
    (avoid : list variable) (inputs : join_inputs A) (target : Typing_env.t)
    (index : Index.t) (use : Typing_env.t) (statics : static_env)
    (vars valuation : env),
    join_result_admits_uses run typing_env_well_formed avoid inputs target ->
    use_at inputs index use ->
    typing_env_satisfied_strictly statics valuation use ->
    typing_env_satisfied_strictly statics valuation (source inputs) ->
    run index use statics valuation ->
    bound_in_terms (source inputs) vars ->
    agrees_in_terms (source inputs) valuation vars ->
    bound_in_terms target vars
    ∧ ∃ valuation' : env,
        typing_env_satisfied_strictly statics valuation' target
        ∧ agrees_in_terms target valuation' vars
        ∧ agrees_on_known use valuation valuation'
        ∧ agrees_on_known (source inputs) valuation valuation'.

(* ======================================================================== *)
(* The exits of a body, and a join that has the contract                    *)
(* ======================================================================== *)

(* [target_good] (FlambdaModelJoinExitsSpec.v) WITHOUT ITS TWO LINES ON
   THE DEFINITIONS OF AN ANALYSIS, and so of no analysis: what the
   contract gives of the valuation of the target gives the property
   [good_h] of it: the valuation satisfies the target and agrees with
   the valuation of the use (which satisfies the use and has
   [good_use]) on what the use and the source know. (The contract
   gives no more: so this is a premise, true of [good_always].) IT
   ASKS MORE OF [good_h] THAN [target_good] DOES: it is supposed of
   every such valuation, also of one for which the definitions of no
   analysis hold. *)
Definition target_good_of_contract {A : Type}
    (good good_use good_h : Typing_env.t -> static_env -> env -> Prop)
    (params : list variable)
    (applications : list (Typing_env.t * list simple))
    (inputs : join_inputs A) (target : Typing_env.t) : Prop :=
  ∀ (index : Index.t) (application : Typing_env.t * list simple)
    (use : Typing_env.t) (statics : static_env)
    (valuation valuation' valuation_use valuation'' : env) (vs : list value),
    nth_error applications index = Some application ->
    use_at inputs index use ->
    good (fst application) statics valuation ->
    bind_params params vs valuation = Some valuation' ->
    agrees_at_use (fst application) params valuation' valuation_use ->
    typing_env_satisfied_strictly statics valuation_use use ->
    good_use use statics valuation_use ->
    typing_env_satisfied_strictly statics valuation'' target ->
    agrees_on_known use valuation_use valuation'' ->
    agrees_on_known (source inputs) valuation_use valuation'' ->
    good_h target statics valuation''.

(* It gives [target_good], of every analysis. *)
Definition target_good_of_contract_gives_statement : Prop :=
  ∀ (A : Type)
    (good good_use good_h : Typing_env.t -> static_env -> env -> Prop)
    (params : list variable)
    (applications : list (Typing_env.t * list simple))
    (inputs : join_inputs A) (target : Typing_env.t)
    (analysis : Analysis.t A),
    target_good_of_contract good good_use good_h params applications inputs
      target ->
    target_good good good_use good_h params applications inputs target
      analysis.

(* [joined_exits_admit_statement] (FlambdaModelJoinExitsSpec.v) FOR A
   JOIN THAT HAS THE CONTRACT ALONE: the same premises, word for
   word, but [join_result_admits_uses] in the place of
   [join_guarantees_on] and [target_good_of_contract] in the place of
   [target_good]; no analysis is named. The same conclusion. *)
Definition contract_exits_admit_statement : Prop :=
  ∀ (good good_use good_h : Typing_env.t -> static_env -> env -> Prop)
    (run : Index.t -> Typing_env.t -> static_env -> env -> Prop)
    (well_formed : Typing_env.t -> Prop) (A : Type) (avoid : list variable)
    (tenv : Typing_env.t) (k : continuation) (params : list variable)
    (metadata : handler_metadata) (body : expr)
    (applications : list (Typing_env.t * list simple))
    (inputs : join_inputs A) (target : Typing_env.t),
    (∀ vars : env,
       exits_shown (within good tenv vars) tenv body k metadata
         applications) ->
    source_shown tenv params metadata (source inputs) ->
    source_known params applications (source inputs) ->
    uses_shown good good_use params metadata applications inputs ->
    join_result_admits_uses run well_formed avoid inputs target ->
    good_runs good good_use run params applications inputs ->
    target_good_of_contract good good_use good_h params applications inputs
      target ->
    exits_admit good good_h tenv body k params metadata target.

(* [target_good_of_contract] holds of the property that every
   valuation has. *)
Definition target_good_of_contract_always_statement : Prop :=
  ∀ (A : Type) (good good_use : Typing_env.t -> static_env -> env -> Prop)
    (params : list variable)
    (applications : list (Typing_env.t * list simple))
    (inputs : join_inputs A) (target : Typing_env.t),
    target_good_of_contract good good_use good_always params applications
      inputs target.

(* [within_target_good_statement] (FlambdaModelJoinExitsSpec.v) for
   [target_good_of_contract]: the same premises and the same
   conclusion, of no analysis. *)
Definition within_target_good_of_contract_statement : Prop :=
  ∀ (A : Type)
    (good good_use good_h : Typing_env.t -> static_env -> env -> Prop)
    (outer : Typing_env.t) (vars_outer : env) (params : list variable)
    (applications : list (Typing_env.t * list simple))
    (inputs : join_inputs A) (target : Typing_env.t),
    (∀ x : variable, typing_env_mentions outer x -> knows (source inputs) x) ->
    (∀ (application : Typing_env.t * list simple) (x : variable),
       application ∈ applications ->
       typing_env_mentions outer x ->
       knows (fst application) x) ->
    (∀ x : variable, typing_env_mentions outer x -> among x params = false) ->
    target_good_of_contract good good_use good_h params applications inputs
      target ->
    target_good_of_contract (within good outer vars_outer) good_use
      (within good_h outer vars_outer) params applications inputs target.
