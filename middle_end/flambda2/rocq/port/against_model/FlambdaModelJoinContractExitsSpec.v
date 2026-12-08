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

(* This file states when a continuation handler can start under the
   target of a join after an exit from the body. The premises relate the
   exits to the recorded uses and require the join contract
   [join_result_admits_uses] (FlambdaModelJoinContractSpec.v), a property
   of a join of the model. They do not require an analysis of the join.
   The file is about the model only. README.md explains the terms model and
   strictly satisfies and, at the words "WHICH JOIN AND WHICH MEET", which
   join is meant. The proofs are in FlambdaModelJoinContractExitsProofs.v.

   [joined_exits_admit_statement] (FlambdaModelJoinExitsSpec.v) states this
   under two premises that name an analysis of the join: [target_good], and
   [join_guarantees_on], which is the contract with an addition on the
   analysis that the n-way join answers. The binary join, the compiler's
   default, answers no analysis and is not in the model. The contract is
   proved of the n-way join, under the premises of
   [types_join_contract_sound], one of which, [meet_expanded_head_sound], the
   model's meet fails.

   [join_result_admits_at_source_statement] gives a valuation that strictly
   satisfies the target. [contract_exits_admit_statement] takes
   [target_good_of_contract] as a premise about the handler property
   [good_h]. This premise implies [target_good] for every analysis, holds
   of [good_always], and is kept by [within] under the conditions that
   [within_target_good_of_contract_statement] states. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList OxCamlOption.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaContainerTypesSpec FlambdaValueSpec FlambdaSemanticsSpec FlambdaExitWorldSpec
  FlambdaBindersSpec FlambdaRunUnderSpec FlambdaClosuresSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaBindingTime FlambdaTypingEnv
  FlambdaTypingEnvSpec FlambdaTypingEnvInvariantSpec
  FlambdaTypingEnvRefinementSpec FlambdaJoinEnv FlambdaJoinSpec
  FlambdaJoinInTermsSpec FlambdaSimplifyHandlersSpec FlambdaSimplifyPassSpec.
From SimplifyAgainstModel Require Import FlambdaModelJoinOnRunsSpec
  FlambdaModelExitsSpec FlambdaModelJoinExitsSpec FlambdaModelJoinContractSpec.
Import ListNotations.

Local Open Scope Z_scope.

(* ======================================================================== *)
(* The contract in the machine, at the variables of the source              *)
(* ======================================================================== *)

(* Under these premises, [vars] binds each target variable allowed in terms.
   A valuation strictly satisfies the target, agrees with [vars] there, and
   agrees with the use valuation on variables known to the use or source. *)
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

(* For a use and an application that satisfy the premises below, [good_h]
   holds of every valuation that strictly satisfies the target and agrees
   with the valuation of the use on what the use and the source know. *)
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

(* [target_good_of_contract] gives [target_good], for every analysis. *)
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

(* For the runs and exits specified by [exits_admit], binding the exit
   values to the handler parameters gives a [good_h] start under [target].
   The premises include the join contract and [target_good_of_contract]. *)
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

(* [target_good_of_contract] holds of [good_always], the property that
   every valuation has. *)
Definition target_good_of_contract_always_statement : Prop :=
  ∀ (A : Type) (good good_use : Typing_env.t -> static_env -> env -> Prop)
    (params : list variable)
    (applications : list (Typing_env.t * list simple))
    (inputs : join_inputs A) (target : Typing_env.t),
    target_good_of_contract good good_use good_always params applications
      inputs target.

(* [within] keeps [target_good_of_contract] when every variable that
   [outer] mentions is known to the source and to each application and is
   not a parameter. *)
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
