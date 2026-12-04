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

(* Lemmas of the model, proved in FlambdaModelLetContExtraAliasProofs.v.
   They carry a judgement [rebuilt_under] of the way up to the environment
   after a fresh variable is defined, or after [Typing_env.add_alias]
   succeeds on two canonical elements. Both cases require a well-formed
   environment before, and that, at the same statics and valuation,
   [good'] for the new environment implies [good] for the old one.
   README.md explains the terms model, the way up and starts.

   The rule of a [Let] added around a rebuilt handler
   ([let_added_rebuilt_statement], FlambdaModelLetAddedSpec.v) asks that the
   [Simple] of the [Let] has the value of its variable from every start
   under the environment of the handler. If the handler is rebuilt before
   the extra parameters are defined and the alias is added,
   [rebuilt_under_defined_statement] and [rebuilt_under_alias_statement]
   give the judgement under the extended environment, with the same
   answers.

   [starts_before_definition_statement] follows
   [add_variable_definition_satisfied_inv_statement] (lines 164 to 171 of
   types/env/FlambdaTypingEnvOperationsSpec.v); [starts_before_alias_statement]
   follows [add_respected_before_statement] (lines 962 to 975 of
   types/aliases/FlambdaEnvAliasesSpec.v) and [add_alias_frame_statement]
   (lines 308 to 329 of FlambdaTypingEnvOperationsSpec.v);
   [rebuilt_under_from_starts_statement] is of the kind of
   [rebuilt_under_stronger_statement] (FlambdaModelExitsSpec.v). *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList OxCamlOption.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaMapSpec FlambdaValueSpec FlambdaHeapSpec FlambdaSemanticsSpec
  FlambdaExitWorldSpec FlambdaRunUnderSpec FlambdaWellFormedSpec
  FlambdaRangeSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaBindingTime FlambdaEnvAliasesSpec FlambdaTypingEnv
  FlambdaTypingEnvSpec FlambdaTypingEnvInvariantSpec.
From SimplifyAgainstModel Require Import FlambdaModelParamsDroppedSpec
  FlambdaModelTagsSpec FlambdaModelExitsSpec.
Import ListNotations.

(* ======================================================================== *)
(* Two [Simple]s that are evaluated alike                                   *)
(* ======================================================================== *)

(* [simple_as] says that two [Simple]s evaluate alike at every start under
   [tenv]: to the same value, or neither to a value. It is symmetric. *)
Definition simple_as_turned_statement : Prop :=
  ∀ (good : Typing_env.t -> static_env -> env -> Prop) (tenv : Typing_env.t)
    (s s' : simple),
    simple_as good tenv s s' -> simple_as good tenv s' s.

(* Two [Simple]s that each evaluate like a third evaluate alike. This
   applies when [canonical_in_terms] holds of both with one canonical
   element (FlambdaTypingEnvRefinementSpec.v). *)
Definition simple_as_both_statement : Prop :=
  ∀ (good : Typing_env.t -> static_env -> env -> Prop) (tenv : Typing_env.t)
    (s s' c : simple),
    simple_as good tenv s c ->
    simple_as good tenv s' c ->
    simple_as good tenv s s'.

(* ======================================================================== *)
(* A start under an environment that says more                              *)
(* ======================================================================== *)

(* A start under [tenv] with [x] defined, where [tenv] does not bind [x], is
   a start under [tenv] with the same variables of the machine and the same
   valuation. *)
Definition starts_before_definition_statement : Prop :=
  ∀ (good good' : Typing_env.t -> static_env -> env -> Prop)
    (tenv : Typing_env.t) (statics : static_env) (vars valuation : env)
    (x : variable) (kind : flambda_kind),
    typing_env_well_formed tenv = true ->
    Typing_env.mem None tenv (Name_var x) = false ->
    (good' (Typing_env.add_variable_definition tenv x kind Name_mode.normal)
       statics valuation ->
     good tenv statics valuation) ->
    starts good'
      (Typing_env.add_variable_definition tenv x kind Name_mode.normal)
      statics vars valuation ->
    starts good tenv statics vars valuation.

(* A start under the environment in which [Typing_env.add_alias] makes the
   canonical elements [c1] and [c2] aliases is a start under [tenv] with the
   same variables of the machine and the same valuation. *)
Definition starts_before_alias_statement : Prop :=
  ∀ (good good' : Typing_env.t -> static_env -> env -> Prop)
    (tenv : Typing_env.t) (statics : static_env) (vars valuation : env)
    (c1 c2 : simple) (result : Typing_env.add_alias_result),
    typing_env_well_formed tenv = true ->
    is_canonical (Typing_env.aliases tenv) c1 ->
    is_canonical (Typing_env.aliases tenv) c2 ->
    Typing_env.add_alias tenv c1 c2 = Some (Ok result) ->
    (good' (Typing_env.add_alias_result_t result) statics valuation ->
     good tenv statics valuation) ->
    starts good' (Typing_env.add_alias_result_t result) statics vars valuation
    ->
    starts good tenv statics vars valuation.

(* ======================================================================== *)
(* The way up under an environment that says more                           *)
(* ======================================================================== *)

(* A judgement [rebuilt_under] under [tenv] holds under [tenv'] when each
   start under [tenv'] is a start under [tenv] from the same variables of
   the machine, perhaps with another valuation. [after] stays the same. *)
Definition rebuilt_under_from_starts_statement : Prop :=
  ∀ (good good' : Typing_env.t -> static_env -> env -> Prop)
    (tenv tenv' : Typing_env.t) (after : answers) (e e' : expr),
    (∀ (statics : static_env) (vars valuation : env),
      starts good' tenv' statics vars valuation ->
      ∃ valuation0 : env, starts good tenv statics vars valuation0) ->
    rebuilt_under good tenv after e e' ->
    rebuilt_under good' tenv' after e e'.

(* Hence a term rebuilt under [tenv] is rebuilt under [tenv] with a fresh
   variable [x] defined. *)
Definition rebuilt_under_defined_statement : Prop :=
  ∀ (good good' : Typing_env.t -> static_env -> env -> Prop)
    (tenv : Typing_env.t) (after : answers) (x : variable)
    (kind : flambda_kind) (e e' : expr),
    typing_env_well_formed tenv = true ->
    Typing_env.mem None tenv (Name_var x) = false ->
    (∀ (statics : static_env) (valuation : env),
      good' (Typing_env.add_variable_definition tenv x kind Name_mode.normal)
        statics valuation ->
      good tenv statics valuation) ->
    rebuilt_under good tenv after e e' ->
    rebuilt_under good'
      (Typing_env.add_variable_definition tenv x kind Name_mode.normal) after
      e e'.

(* Hence a term rebuilt under [tenv] is rebuilt under the environment in
   which [Typing_env.add_alias] makes the canonical elements [c1] and [c2]
   aliases. *)
Definition rebuilt_under_alias_statement : Prop :=
  ∀ (good good' : Typing_env.t -> static_env -> env -> Prop)
    (tenv : Typing_env.t) (after : answers) (c1 c2 : simple)
    (result : Typing_env.add_alias_result) (e e' : expr),
    typing_env_well_formed tenv = true ->
    is_canonical (Typing_env.aliases tenv) c1 ->
    is_canonical (Typing_env.aliases tenv) c2 ->
    Typing_env.add_alias tenv c1 c2 = Some (Ok result) ->
    (∀ (statics : static_env) (valuation : env),
      good' (Typing_env.add_alias_result_t result) statics valuation ->
      good tenv statics valuation) ->
    rebuilt_under good tenv after e e' ->
    rebuilt_under good' (Typing_env.add_alias_result_t result) after e e'.
