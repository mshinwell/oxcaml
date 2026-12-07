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

(* The two statements, proved in SimplifyLetContKeptJoinContractProofs.v,
   conclude [exits_admit] (FlambdaModelExitsSpec.v). Suppose the body
   starts under [tenv] in range with closed static code. If it exits by
   [k] with values of the handler's kinds and subkinds and those values
   bind to its parameters, the handler can start under the join target
   [target]. Both starts have the property [within_all good outers]. Each
   outer typing environment is paired with a valuation, is well formed,
   and knows only variables that [tenv] knows ([outers_known]). README.md
   explains the terms and describes the modelled join and meet.

   Each statement is one of SimplifyLetContKeptJoinSpec.v with two premises
   changed and no analysis named. [join_result_admits_uses]
   (FlambdaModelJoinContractSpec.v), the contract of a join, replaces
   [join_guarantees_on], the contract with an addendum on the analysis of the
   n-way join. [target_good_of_contract] (FlambdaModelJoinContractExitsSpec.v)
   replaces [target_good]. It drops the two [definitions_hold] hypotheses
   about the analysis and keeps the other hypotheses on the application,
   the use and the target valuation. Under those hypotheses it requires
   [good] of the target valuation. The model proves it for
   [good_always] and shows that [within] keeps it
   ([within_target_good_of_contract]). The proofs use [contract_exits_admit].

   The contract is proved for the n-way join by [types_join_contract_sound]
   (SimplifyTypesJoinContractSpec.v), under premises that stay assumed, one of
   which, [meet_expanded_head_sound], the model's meet fails. The binary join,
   which is the compiler's default, is not modelled. *)

From Stdlib Require Import ZArith List.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaContainerTypesSpec FlambdaValueSpec FlambdaSemanticsSpec FlambdaBindersSpec
  FlambdaSubkindSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaBindingTime FlambdaTypingEnv FlambdaTypingEnvSpec
  FlambdaTypingEnvInvariantSpec FlambdaMeetSpec FlambdaMeetKeepsSpec
  FlambdaJoinEnv FlambdaJoinSpec FlambdaJoinInTermsSpec.
From SimplifyAgainstModel Require Import FlambdaModelJoinOnRunsSpec
  FlambdaModelExitsSpec FlambdaModelJoinExitsSpec FlambdaModelJoinContractSpec
  FlambdaModelJoinContractExitsSpec.
From SimplifyAgainstModel Require Import SimplifyJoinDefineSpec
  SimplifyJoinUseEnvSpec SimplifyJoinHandlerNoJoinSpec SimplifyExprFormsSpec.
Import ListNotations.

(* ======================================================================== *)
(* The exits of a body and a join that has the contract                     *)
(* ======================================================================== *)

(* This is [join_of_uses_admits_statement] (SimplifyLetContKeptJoinSpec.v),
   with [join_result_admits_uses] in place of [join_guarantees_on] and
   [target_good_of_contract] in place of [target_good]. *)
Definition join_contract_of_uses_admits_statement : Prop :=
  forall (good : Typing_env.t -> static_env -> env -> Prop) (A : Type)
    (avoid : list variable) (tenv : Typing_env.t) (k : continuation)
    (params : list variable) (kinds : list (flambda_kind * param_subkind))
    (metadata : handler_metadata) (body : expr)
    (applications : list (Typing_env.t * list simple))
    (inputs : join_inputs A) (target : Typing_env.t)
    (outers : list (Typing_env.t * env)),
    typing_env_well_formed tenv = true ->
    NoDup params ->
    Forall (fun x => Typing_env.mem None tenv (Name_var x) = false) params ->
    hm_params_kinds metadata = map fst kinds ->
    hm_params_subkinds metadata = map snd kinds ->
    exits_shown_all good tenv body k metadata applications ->
    uses_know tenv applications ->
    params_defined tenv params (map fst kinds) (source inputs) ->
    typing_env_well_formed (source inputs) = true ->
    Forall2
      (fun application use =>
         use_made good (fst application) params kinds (snd application)
           (snd use))
      applications (uses inputs) ->
    join_result_admits_uses
      (fun (_ : Index.t) (use : Typing_env.t) => run_with_values use)
      typing_env_invariant avoid inputs target ->
    target_good_of_contract good use_good good params applications inputs
      target ->
    outers_known tenv outers ->
    exits_admit (within_all good outers) (within_all good outers) tenv body k
      params metadata target.

(* This is the statement above with the uses of [inputs] in the reverse
   order of [applications], each with an identifier, the form in which
   [join_contract_shown] (SimplifyTypesJoinContractSpec.v) gives them. It
   is [join_of_uses_reversed_admits_statement] with the same two changes. *)
Definition join_contract_of_uses_reversed_admits_statement : Prop :=
  forall (good : Typing_env.t -> static_env -> env -> Prop) (A : Type)
    (avoid : list variable) (tenv : Typing_env.t) (k : continuation)
    (params : list variable) (kinds : list (flambda_kind * param_subkind))
    (metadata : handler_metadata) (body : expr)
    (applications : list (Typing_env.t * list simple)) (ids : list A)
    (use_ms : list Typing_env.t) (inputs : join_inputs A)
    (target : Typing_env.t) (outers : list (Typing_env.t * env)),
    typing_env_well_formed tenv = true ->
    NoDup params ->
    Forall (fun x => Typing_env.mem None tenv (Name_var x) = false) params ->
    hm_params_kinds metadata = map fst kinds ->
    hm_params_subkinds metadata = map snd kinds ->
    exits_shown_all good tenv body k metadata (rev applications) ->
    uses_know tenv applications ->
    params_defined tenv params (map fst kinds) (source inputs) ->
    typing_env_well_formed (source inputs) = true ->
    Forall2
      (fun application use_m =>
         use_made good (fst application) params kinds (snd application)
           use_m)
      applications use_ms ->
    length ids = length use_ms ->
    uses inputs = rev (combine ids use_ms) ->
    join_result_admits_uses
      (fun (_ : Index.t) (use : Typing_env.t) => run_with_values use)
      typing_env_invariant avoid inputs target ->
    target_good_of_contract good use_good good params (rev applications)
      inputs target ->
    outers_known tenv outers ->
    exits_admit (within_all good outers) (within_all good outers) tenv body k
      params metadata target.
