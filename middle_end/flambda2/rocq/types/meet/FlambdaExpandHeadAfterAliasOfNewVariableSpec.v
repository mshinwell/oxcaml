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



(* This file describes lookups after a variable is made an alias of a symbol.

   All three statements assume
   [env_after_alias_of_new_variable tenv x k (Symbol m) tenv']
   (FlambdaMeetEnvAliasToSymbolSpec.v): [tenv'] is [tenv] after [x] is
   defined at the kind [k] and [Typing_env.add_alias] makes [Symbol m] the
   canonical element of [x], with [x] given the alias type of [m].

   - [after_alias_of_new_variable_other_name_statement]: names other
     than [x].
   - [after_alias_of_new_variable_expand_head_statement]: the alias type
     of [x].
   - [after_alias_of_new_variable_expand_head_other_statement]: types
     that are not an alias of [x].

   The proofs are in FlambdaExpandHeadAfterAliasOfNewVariableProofs.v. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaContainerTypesSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaBindingTime FlambdaEnvAliases FlambdaEnvAliasesSpec
  FlambdaTypingEnv FlambdaExpandHead FlambdaMeetEnvAliasStepSpec
  FlambdaMeetEnvAliasToSymbolSpec.
Import ListNotations.

(* At a name [n] other than [x], [Typing_env.find] answers at [tenv'] as
   at [tenv], with every kind expected and with none. At each kind,
   [name_type_found] (a type found that is neither an alias nor bottom)
   holds at [tenv'] exactly where it holds at [tenv]. *)
Definition after_alias_of_new_variable_other_name_statement : Prop :=
  ∀ (tenv : Typing_env.t) (x : variable) (k : flambda_kind) (m : symbol)
    (tenv' : Typing_env.t) (n : name),
    env_after_alias_of_new_variable tenv x k (Symbol m) tenv' ->
    n <> Name_var x ->
    (∀ kind : option flambda_kind,
       Typing_env.find tenv' n kind = Typing_env.find tenv n kind)
    ∧ ∀ kind : flambda_kind,
        name_type_found tenv' kind n <-> name_type_found tenv kind n.

(* The alias type of [x] at the kind [k] expands at [tenv'] to what
   [expand_head_of_alias_type] answers for [Symbol m] at [tenv], if [Symbol m]
   is its own canonical element in [tenv'], with the name mode ignored. *)
Definition after_alias_of_new_variable_expand_head_statement : Prop :=
  ∀ (tenv : Typing_env.t) (x : variable) (k : flambda_kind) (m : symbol)
    (tenv' : Typing_env.t),
    env_after_alias_of_new_variable tenv x k (Symbol m) tenv' ->
    Typing_env.get_canonical_simple_ignoring_name_mode tenv' (Symbol m)
    = Symbol m ->
    expand_head tenv' (alias_type_of k (Var x))
    = expand_head_of_alias_type tenv k (Symbol m).

(* A type [ty] that is not an alias of [Var x] expands at [tenv'] as at
   [tenv], if the aliases of [tenv] do not mention [x] ([aliases_mention],
   FlambdaEnvAliasesSpec.v). *)
Definition after_alias_of_new_variable_expand_head_other_statement : Prop :=
  ∀ (tenv : Typing_env.t) (x : variable) (k : flambda_kind) (m : symbol)
    (tenv' : Typing_env.t) (ty : flambda_type),
    env_after_alias_of_new_variable tenv x k (Symbol m) tenv' ->
    ~ aliases_mention (Typing_env.aliases tenv) (Name_var x) ->
    get_alias_opt ty <> Some (Var x) ->
    expand_head tenv' ty = expand_head tenv ty.
