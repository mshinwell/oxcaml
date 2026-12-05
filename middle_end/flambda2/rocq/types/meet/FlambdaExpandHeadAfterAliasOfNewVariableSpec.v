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



(* This file states what [Typing_env.find] and the expansion of a type
   answer after a variable is defined and made an alias of a symbol,
   from what they answer in the environment that the variable is
   defined in.

   Each statement has the premise
   [env_after_alias_of_new_variable tenv x k (Symbol m) tenv']
   (FlambdaMeetEnvAliasToSymbolSpec.v). It says the following.
   [Typing_env.add_variable_definition] defines [x] in [tenv] at the
   kind [k] with the normal name mode. In the environment that this
   gives, [Typing_env.add_alias] answers a result for [Var x] and
   [Symbol m], in which the name demoted is [x] and the canonical
   element is [Symbol m]. [tenv'] is the typing environment of that
   result in which [x] has the alias type of [m] at the kind [k]. The
   premise does not ask that [tenv] has no entry for [x].

   FlambdaTypingEnvAfterAliasSpec.v and
   FlambdaExpandHeadAfterAliasSpec.v state what the lookups answer at
   [tenv'] from what they answer after the definition of [x]. At a
   name other than [x], the definition of [x] changes neither the
   lookup in the map from names to types nor [Typing_env.find]. The
   three statements of this file are from what the lookups answer at
   [tenv].

   - A name other than [x]. [Typing_env.find] answers at [tenv'] as
     at [tenv], with every kind expected and with none. At each kind,
     [name_type_found] (FlambdaMeetEnvAliasStepSpec.v) holds at
     [tenv'] exactly where it holds at [tenv]. It says that
     [Typing_env.find] answers, for the name at the kind, a type that
     is neither an alias nor the bottom type.
   - The alias type of [x]. If the canonical element of [Symbol m] in
     [tenv'], with the name mode ignored, is [Symbol m], the alias
     type of [Var x] at the kind [k] expands at [tenv'] to what
     [expand_head_of_alias_type tenv k (Symbol m)] answers
     (FlambdaExpandHead.v). That function looks up [m] in [tenv] at
     the kind [k]. It answers [None] where no type is found or the
     type found is an alias.
   - Another type. A type for which [get_alias_opt] does not answer
     [Some (Var x)], which is a type that is not an alias of [Var x]
     at any kind, expands at [tenv'] as at [tenv], if the aliases of
     [tenv] do not mention [x] ([aliases_mention],
     FlambdaEnvAliasesSpec.v).

   The proofs are in FlambdaExpandHeadAfterAliasOfNewVariableProofs.v. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaMapSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaBindingTime FlambdaEnvAliases FlambdaEnvAliasesSpec
  FlambdaTypingEnv FlambdaExpandHead FlambdaMeetEnvAliasStepSpec
  FlambdaMeetEnvAliasToSymbolSpec.
Import ListNotations.

(* [env_after_alias_of_new_variable tenv x k (Symbol m) tenv'] holds,
   and the name [n] is not [Name_var x]. Then [Typing_env.find]
   answers for [n] in [tenv'] as in [tenv], with every kind expected
   and with none. For each kind, [name_type_found] holds of [tenv'],
   the kind and [n] exactly where it holds of [tenv], the same kind
   and [n]. *)
Definition after_alias_of_new_variable_other_name_statement : Prop :=
  ∀ (tenv : Typing_env.t) (x : variable) (k : flambda_kind) (m : symbol)
    (tenv' : Typing_env.t) (n : name),
    env_after_alias_of_new_variable tenv x k (Symbol m) tenv' ->
    n <> Name_var x ->
    (∀ kind : option flambda_kind,
       Typing_env.find tenv' n kind = Typing_env.find tenv n kind)
    ∧ ∀ kind : flambda_kind,
        name_type_found tenv' kind n <-> name_type_found tenv kind n.

(* [env_after_alias_of_new_variable tenv x k (Symbol m) tenv'] holds,
   and the canonical element of [Symbol m] in [tenv'], with the name
   mode ignored, is [Symbol m]. Then
   [expand_head tenv' (alias_type_of k (Var x))] is equal to
   [expand_head_of_alias_type tenv k (Symbol m)]. The two can be
   [None]. *)
Definition after_alias_of_new_variable_expand_head_statement : Prop :=
  ∀ (tenv : Typing_env.t) (x : variable) (k : flambda_kind) (m : symbol)
    (tenv' : Typing_env.t),
    env_after_alias_of_new_variable tenv x k (Symbol m) tenv' ->
    Typing_env.get_canonical_simple_ignoring_name_mode tenv' (Symbol m)
    = Symbol m ->
    expand_head tenv' (alias_type_of k (Var x))
    = expand_head_of_alias_type tenv k (Symbol m).

(* [env_after_alias_of_new_variable tenv x k (Symbol m) tenv'] holds,
   and the aliases of [tenv] do not mention [x]. [get_alias_opt ty]
   is not [Some (Var x)]: the type [ty] is not an alias of [Var x].
   Then [expand_head tenv' ty] is equal to [expand_head tenv ty]. *)
Definition after_alias_of_new_variable_expand_head_other_statement : Prop :=
  ∀ (tenv : Typing_env.t) (x : variable) (k : flambda_kind) (m : symbol)
    (tenv' : Typing_env.t) (ty : flambda_type),
    env_after_alias_of_new_variable tenv x k (Symbol m) tenv' ->
    ~ aliases_mention (Typing_env.aliases tenv) (Name_var x) ->
    get_alias_opt ty <> Some (Var x) ->
    expand_head tenv' ty = expand_head tenv ty.
