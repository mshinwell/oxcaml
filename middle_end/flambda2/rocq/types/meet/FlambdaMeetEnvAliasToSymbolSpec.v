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



(* This file describes the typing environment after an equation makes
   a variable that has just been defined an alias of a symbol.

   FlambdaMeetEnvAliasStepSpec.v states what [Meet_env.add_equation]
   and [Flambda2_types.add_equation] answer when a variable that the
   environment has just defined gets the alias type of a simple. Two
   of its premises are that [Typing_env.add_alias] answers a result,
   and that in the result the variable is the name demoted, the name
   that is no longer canonical, and the simple is the canonical
   element. This file names the typing environment after the step as
   a relation. For a simple that is a symbol, it derives those two
   premises from conditions on the aliases of the environment before
   the variable is defined.

   - Let [defined] be [tenv] after the definition of the variable
     [x] at the kind [k] with the normal name mode.
     [env_after_alias_of_new_variable tenv x k s tenv'] holds when
     [Typing_env.add_alias defined (Var x) s] answers
     [Some (Ok result)] for a [result] in which [Name_var x] is the
     name demoted and [s] is the canonical element, and [tenv'] is
     [Typing_env.replace_equation] of the typing environment of
     [result], of [Name_var x] and of [alias_type_of k s]. For given
     [tenv], [x], [k] and [s], at most one [tenv'] is related.
   - The definition of a variable does not change the aliases.
   - [Typing_env.add_alias] of a variable and a symbol answers a
     result, with the variable as the name demoted and the symbol as
     the canonical element, if the aliases do not list the variable
     among the aliases of the variable itself or of the symbol. In
     the order that chooses the canonical element, a symbol comes
     before every variable, whatever their binding times.
   - The aliases mention a variable ([aliases_mention],
     FlambdaEnvAliasesSpec.v) if they demote it, demote a name to
     it, list it among the aliases of an element, or list a name
     among its aliases. A variable that the aliases of [tenv] do not
     mention is its own canonical element in [tenv], with the name
     mode ignored, and the condition above holds of it after it is
     defined.
   - For a symbol and a fuel that is not zero, the last statement
     gives conditions on the environment before the definition of
     the variable under which a related environment [tenv'] exists,
     [Meet_env.add_equation] answers [Some (Meet_env.create tenv')]
     and [Flambda2_types.add_equation] answers [Some tenv'].

   The proofs are in FlambdaMeetEnvAliasToSymbolProofs.v. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaMapSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaBindingTime FlambdaEnvAliases FlambdaEnvAliasesSpec
  FlambdaTypingEnv FlambdaMeetGrammar FlambdaExpandHead FlambdaMeetEnv
  FlambdaMeet FlambdaMeetSpec FlambdaMeetEnvAliasStepSpec.
Import ListNotations.

(* ======================================================================== *)
(* The environment after the step                                           *)
(* ======================================================================== *)

(* Let [defined] be [tenv] after the definition of [x] at the kind
   [k] with the normal name mode. The relation holds when
   [Typing_env.add_alias defined (Var x) s] answers [Some (Ok result)]
   for some [result] in which [Name_var x] is the name demoted and
   [s] is the canonical element, and [tenv'] is
   [Typing_env.replace_equation] of the typing environment of
   [result], of [Name_var x] and of [alias_type_of k s]. *)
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

(* For given [tenv], [x], [k] and [s], at most one [tenv'] satisfies
   [env_after_alias_of_new_variable tenv x k s tenv']. *)
Definition env_after_alias_of_new_variable_functional_statement : Prop :=
  ∀ (tenv : Typing_env.t) (x : variable) (k : flambda_kind) (s : simple)
    (tenv1 tenv2 : Typing_env.t),
    env_after_alias_of_new_variable tenv x k s tenv1 ->
    env_after_alias_of_new_variable tenv x k s tenv2 ->
    tenv1 = tenv2.

(* ======================================================================== *)
(* The answer of [Typing_env.add_alias] for a variable and a symbol         *)
(* ======================================================================== *)

(* The definition of a variable does not change the aliases of the
   environment. *)
Definition add_variable_definition_aliases_statement : Prop :=
  ∀ (tenv : Typing_env.t) (x : variable) (k : flambda_kind)
    (name_mode : Name_mode.t),
    Typing_env.aliases (Typing_env.add_variable_definition tenv x k name_mode)
    = Typing_env.aliases tenv.

(* The aliases of [tenv] do not list the variable [x] among the
   aliases of [x] or among the aliases of the symbol [m]
   ([listed_alias], FlambdaEnvAliasesSpec.v). Then
   [Typing_env.add_alias] of [x] and [m] answers a result, in which
   [x] is the name demoted and [m] is the canonical element. *)
Definition add_alias_of_variable_and_symbol_statement : Prop :=
  ∀ (tenv : Typing_env.t) (x : variable) (m : symbol),
    ~ listed_alias (Typing_env.aliases tenv) (Var x) (Name_var x) ->
    ~ listed_alias (Typing_env.aliases tenv) (Symbol m) (Name_var x) ->
    ∃ result : Typing_env.add_alias_result,
      Typing_env.add_alias tenv (Var x) (Symbol m) = Some (Ok result)
      ∧ Typing_env.demoted_name result = Name_var x
      ∧ Typing_env.canonical_element result = Symbol m.

(* The aliases of [tenv] do not mention the variable [x]. Then the
   canonical element of [Var x] in [tenv], with the name mode ignored,
   is [Var x]. In [tenv] after the definition of [x], at any kind and
   any name mode, [Typing_env.add_alias] of [Var x] and a symbol [m]
   answers [Some (Ok result)] for some [result] in which [Name_var x]
   is the name demoted and [Symbol m] is the canonical element. *)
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

(* The bottom flag of [tenv] is false, the map from names to types
   of [tenv] has no entry for the variable [x], and the aliases of
   [tenv] do not mention [x]. The canonical element of [Symbol m] in
   [tenv], with the name mode ignored, is [Symbol m]. At the kind [k],
   [Typing_env.find] answers a type for [Name_symbol m] in [tenv] that
   is not an alias and whose description is [Unknown] or [Ok]
   ([name_type_found], FlambdaMeetEnvAliasStepSpec.v). [defined] is
   [tenv] after the definition of [x] at [k] with the normal name
   mode. The fuel is not zero. Then there is a [tenv'] with
   [env_after_alias_of_new_variable tenv x k (Symbol m) tenv'].
   [Meet_env.add_equation], from [Meet_env.create defined], on
   [Name_var x] and [alias_type_of k (Symbol m)], with
   [Meet.meet_expanded_head join choices fuel] for the meet, answers
   [Some (Meet_env.create tenv')]. [Flambda2_types.add_equation], on
   [defined] with the same join, choices and fuel, answers
   [Some tenv']. *)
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
