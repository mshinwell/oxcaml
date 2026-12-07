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



(* This file describes how a new variable becomes an alias of a symbol.

   [env_after_alias_of_new_variable] relates a typing environment [tenv]
   to the environment after a variable [x] is defined in [tenv] and then
   given the alias type of a simple [s]. The equation statements of
   FlambdaMeetEnvAliasStepSpec.v assume, among other things, that
   [Typing_env.add_alias] returns a result that demotes [x] to [s]: [x]
   ceases to be canonical and [s] is the canonical element. For a symbol,
   this file derives that result from conditions on the aliases of [tenv],
   and its last statement gives what [Meet_env.add_equation] and
   [Flambda2_types.add_equation] answer.

   The README.md of middle_end/flambda2/rocq/ explains the term statement.
   The proofs are in FlambdaMeetEnvAliasToSymbolProofs.v. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaContainerTypesSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaBindingTime FlambdaEnvAliases FlambdaEnvAliasesSpec
  FlambdaTypingEnv FlambdaMeetGrammar FlambdaExpandHead FlambdaMeetEnv
  FlambdaMeet FlambdaMeetSpec FlambdaMeetEnvAliasStepSpec.
Import ListNotations.

(* ======================================================================== *)
(* The environment after the step                                           *)
(* ======================================================================== *)

(* [tenv'] is [tenv] after the definition of [x] at [k] with the normal
   name mode and then the equation that gives [x] the alias type of [s],
   when [Typing_env.add_alias] answers a result that demotes [x] to [s]. *)
Definition env_after_alias_of_new_variable (tenv : Typing_env.t)
    (x : variable) (k : flambda_kind) (s : simple) (tenv' : Typing_env.t)
    : Prop :=
  ∃ result : Typing_env.add_alias_result,
    Typing_env.add_alias
      (Typing_env.add_variable_definition tenv x k Name_mode.normal) (Var x)
      s
    = Some (Ok result)
    ∧ Typing_env.demoted_name result = Name_var x
    ∧ Typing_env.canonical_element result = s
    ∧ tenv'
      = Typing_env.replace_equation (Typing_env.add_alias_result_t result)
          (Name_var x) (alias_type_of k s).

(* At most one environment is related to given [tenv], [x], [k] and [s]. *)
Definition env_after_alias_of_new_variable_functional_statement : Prop :=
  ∀ (tenv : Typing_env.t) (x : variable) (k : flambda_kind) (s : simple)
    (tenv1 tenv2 : Typing_env.t),
    env_after_alias_of_new_variable tenv x k s tenv1 ->
    env_after_alias_of_new_variable tenv x k s tenv2 ->
    tenv1 = tenv2.

(* ======================================================================== *)
(* The answer of [Typing_env.add_alias] for a variable and a symbol         *)
(* ======================================================================== *)

(* The definition of a variable does not change the aliases. *)
Definition add_variable_definition_aliases_statement : Prop :=
  ∀ (tenv : Typing_env.t) (x : variable) (k : flambda_kind)
    (name_mode : Name_mode.t),
    Typing_env.aliases (Typing_env.add_variable_definition tenv x k name_mode)
    = Typing_env.aliases tenv.

(* In the order that chooses the canonical element, a symbol comes before
   every variable, whatever their binding times. *)
Definition add_alias_of_variable_and_symbol_statement : Prop :=
  ∀ (tenv : Typing_env.t) (x : variable) (m : symbol),
    ~ listed_alias (Typing_env.aliases tenv) (Var x) (Name_var x) ->
    ~ listed_alias (Typing_env.aliases tenv) (Symbol m) (Name_var x) ->
    ∃ result : Typing_env.add_alias_result,
      Typing_env.add_alias tenv (Var x) (Symbol m) = Some (Ok result)
      ∧ Typing_env.demoted_name result = Name_var x
      ∧ Typing_env.canonical_element result = Symbol m.

(* If the aliases of [tenv] do not mention [x] ([aliases_mention]), [Var x]
   is its own canonical element when lookup ignores name mode, and after the
   definition of [x] [Typing_env.add_alias] answers a result that demotes [x]
   to [m]. *)
Definition add_alias_of_unmentioned_variable_and_symbol_statement : Prop :=
  ∀ (tenv : Typing_env.t) (x : variable) (k : flambda_kind)
    (name_mode : Name_mode.t) (m : symbol),
    ~ aliases_mention (Typing_env.aliases tenv) (Name_var x) ->
    Typing_env.get_canonical_simple_ignoring_name_mode tenv (Var x) = Var x
    ∧ (∃ result : Typing_env.add_alias_result,
        Typing_env.add_alias
          (Typing_env.add_variable_definition tenv x k name_mode) (Var x)
          (Symbol m)
        = Some (Ok result)
        ∧ Typing_env.demoted_name result = Name_var x
        ∧ Typing_env.canonical_element result = Symbol m).

(* ======================================================================== *)
(* The equation that makes a new variable an alias of a symbol              *)
(* ======================================================================== *)

(* Under the stated conditions, some related [tenv'] gives both answers:
   [Some (Meet_env.create tenv')] for [Meet_env.add_equation] and
   [Some tenv'] for [Flambda2_types.add_equation]. *)
Definition add_equation_alias_of_new_variable_to_symbol_statement : Prop :=
  ∀ (join : join_scoped_envs) (choices : meet_choices) (fuel : nat)
    (tenv : Typing_env.t) (x : variable) (k : flambda_kind) (m : symbol),
    let defined :=
      Typing_env.add_variable_definition tenv x k Name_mode.normal
    in
    fuel <> 0%nat ->
    Typing_env.is_bottom tenv = false ->
    Keyed.lookup name_eqb (Name_var x) (Typing_env.names_to_types tenv)
    = None ->
    ~ aliases_mention (Typing_env.aliases tenv) (Name_var x) ->
    Typing_env.get_canonical_simple_ignoring_name_mode tenv (Symbol m)
    = Symbol m ->
    name_type_found tenv k (Name_symbol m) ->
    ∃ tenv' : Typing_env.t,
      env_after_alias_of_new_variable tenv x k (Symbol m) tenv'
      ∧ Meet_env.add_equation (Meet_env.create defined) (Name_var x)
          (alias_type_of k (Symbol m))
          (Meet.meet_expanded_head join choices fuel)
        = Some (Meet_env.create tenv')
      ∧ Flambda2_types.add_equation join choices fuel defined (Name_var x)
          (alias_type_of k (Symbol m))
        = Some tenv'.
