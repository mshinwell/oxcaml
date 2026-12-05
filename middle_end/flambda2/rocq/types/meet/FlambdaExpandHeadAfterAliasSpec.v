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



(* This file states what the expansion of a type answers at the typing
   environment after a variable is made an alias of a symbol.

   Let [result] be the result that [Typing_env.add_alias] answers for
   [Var x] and [Symbol m] in an environment [tenv]. The environment
   after is [env_after_alias_to_symbol result x k m]
   (FlambdaTypingEnvAfterAliasSpec.v): what
   [Typing_env.replace_equation] answers for the typing environment
   of [result], [Name_var x] and the alias type of [m] at the kind
   [k]. FlambdaMeetEnvAliasStepSpec.v and
   FlambdaMeetEnvAliasOfBlockSpec.v state, under their premises, that
   the equation which makes a variable an alias of a symbol answers
   this environment. The statements of this file do not have those
   premises.

   [expand_head] (FlambdaExpandHead.v) expands a type. For an alias
   type of a simple it takes the canonical element of the simple at
   the name mode of types. Where that element is a name, it answers
   what [expand_head_of_alias_type] answers for it: the expanded type
   of the type that [Typing_env.find] answers for the name at the
   kind of the alias type, or [None] where no type is found or the
   type found is an alias.

   - A name other than [x], at each kind. [name_type_found]
     (FlambdaMeetEnvAliasStepSpec.v) holds in the environment after
     exactly where it holds in [tenv]. It says that
     [Typing_env.find] answers, for the name at the kind, a type that
     is neither an alias nor the bottom type.
   - The alias type of [x]. In the environment after, the alias type
     of [Var x] at the kind [k] and the alias type of [Symbol m] at
     [k] expand to the same answer, and that answer is what
     [expand_head_of_alias_type tenv k (Symbol m)] answers, which
     looks up [m] in [tenv]. The answer is [None] on both sides where
     [tenv] has no type for [m] at [k]. The premises: the map from
     names to types of [tenv] has an entry for [x]; and the canonical
     element of [Symbol m] in the environment after, with the name
     mode ignored, is [Symbol m].
   - Another type. A type for which [get_alias_opt] does not answer
     [Some (Var x)], which is a type that is not an alias of [Var x]
     at any kind, expands in the environment after as in [tenv], if
     the aliases of [tenv] do not mention [x] ([aliases_mention],
     FlambdaEnvAliasesSpec.v). Where they mention [x], the expansion
     of another type can change: the operation can make another alias
     of [x] an alias of the symbol.

   The proofs are in FlambdaExpandHeadAfterAliasProofs.v. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaMapSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaBindingTime FlambdaEnvAliases FlambdaEnvAliasesSpec
  FlambdaTypingEnv FlambdaExpandHead FlambdaMeetEnvAliasStepSpec
  FlambdaTypingEnvAfterAliasSpec.
Import ListNotations.

(* ======================================================================== *)
(* The type found for another name                                          *)
(* ======================================================================== *)

(* [Typing_env.add_alias tenv (Var x) (Symbol m)] answers
   [Some (Ok result)], and the name [n] is not [Name_var x]. Then,
   for each kind, [name_type_found] holds of
   [env_after_alias_to_symbol result x k m], the kind and [n] exactly
   where it holds of [tenv], the same kind and [n]. *)
Definition after_alias_name_type_found_statement : Prop :=
  ∀ (tenv : Typing_env.t) (x : variable) (k : flambda_kind) (m : symbol)
    (result : Typing_env.add_alias_result) (kind : flambda_kind) (n : name),
    Typing_env.add_alias tenv (Var x) (Symbol m) = Some (Ok result) ->
    n <> Name_var x ->
    (name_type_found (env_after_alias_to_symbol result x k m) kind n
     <-> name_type_found tenv kind n).

(* ======================================================================== *)
(* The expansion of the alias type of the variable                          *)
(* ======================================================================== *)

(* [Typing_env.add_alias tenv (Var x) (Symbol m)] answers
   [Some (Ok result)]. The map from names to types of [tenv] has an
   entry for [Name_var x]. [after] is
   [env_after_alias_to_symbol result x k m]; the canonical element of
   [Symbol m] in [after], with the name mode ignored, is [Symbol m].
   Then [expand_head after (alias_type_of k (Var x))] is equal to
   [expand_head after (alias_type_of k (Symbol m))], and that is
   equal to [expand_head_of_alias_type tenv k (Symbol m)]. The three
   can be [None]. *)
Definition after_alias_expand_head_statement : Prop :=
  ∀ (tenv : Typing_env.t) (x : variable) (k : flambda_kind) (m : symbol)
    (result : Typing_env.add_alias_result),
    let after := env_after_alias_to_symbol result x k m in
    Typing_env.add_alias tenv (Var x) (Symbol m) = Some (Ok result) ->
    Keyed.lookup name_eqb (Name_var x) (Typing_env.names_to_types tenv)
    <> None ->
    Typing_env.get_canonical_simple_ignoring_name_mode after (Symbol m)
    = Symbol m ->
    expand_head after (alias_type_of k (Var x))
    = expand_head after (alias_type_of k (Symbol m))
    ∧ expand_head after (alias_type_of k (Symbol m))
      = expand_head_of_alias_type tenv k (Symbol m).

(* ======================================================================== *)
(* The expansion of another type                                            *)
(* ======================================================================== *)

(* [Typing_env.add_alias tenv (Var x) (Symbol m)] answers
   [Some (Ok result)], and the aliases of [tenv] do not mention [x].
   [get_alias_opt ty] is not [Some (Var x)]: the type [ty] is not an
   alias of [Var x]. Then
   [expand_head (env_after_alias_to_symbol result x k m) ty] is equal
   to [expand_head tenv ty]. *)
Definition after_alias_expand_head_other_statement : Prop :=
  ∀ (tenv : Typing_env.t) (x : variable) (k : flambda_kind) (m : symbol)
    (result : Typing_env.add_alias_result) (ty : flambda_type),
    Typing_env.add_alias tenv (Var x) (Symbol m) = Some (Ok result) ->
    ~ aliases_mention (Typing_env.aliases tenv) (Name_var x) ->
    get_alias_opt ty <> Some (Var x) ->
    expand_head (env_after_alias_to_symbol result x k m) ty
    = expand_head tenv ty.
