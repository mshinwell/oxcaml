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



(* The expansion of a type after a variable is made an alias of a symbol.

   Suppose [Typing_env.add_alias tenv (Var x) (Symbol m)] answers
   [Some (Ok result)]. The environment after is
   [env_after_alias_to_symbol result x k m]
   (FlambdaTypingEnvAfterAliasSpec.v): [Typing_env.replace_equation] gives
   [x] the alias type of [m] at the kind [k] in the typing environment of
   [result]. Under their premises, FlambdaMeetEnvAliasStepSpec.v and
   FlambdaMeetEnvAliasOfBlockSpec.v state that the equation which makes
   [x] an alias of [m] answers this environment. For an alias type,
   [expand_head] (FlambdaExpandHead.v) calls [expand_head_of_alias_type]
   if it finds a canonical element at the name mode of types.

   Under their respective premises, the three statements give these results:
   - [after_alias_name_type_found_statement]: [name_type_found]
     (FlambdaMeetEnvAliasStepSpec.v) holds after as in [tenv], at a name
     other than [x] and at each kind.
   - [after_alias_expand_head_statement]: the alias types of [Var x] and
     of [Symbol m] expand to what [expand_head_of_alias_type] answers for
     [Symbol m] in [tenv].
   - [after_alias_expand_head_other_statement]: a type that is not an
     alias of [Var x] expands as in [tenv], if the aliases of [tenv] do
     not mention [x].

   The proofs are in FlambdaExpandHeadAfterAliasProofs.v. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaContainerTypesSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaBindingTime FlambdaEnvAliases FlambdaEnvAliasesSpec
  FlambdaTypingEnv FlambdaExpandHead FlambdaMeetEnvAliasStepSpec
  FlambdaTypingEnvAfterAliasSpec.
Import ListNotations.

(* ======================================================================== *)
(* The type found for another name                                          *)
(* ======================================================================== *)

(* [n] is a name other than [x]. At every kind, [name_type_found] holds
   of [n] in the environment after exactly where it holds in [tenv]. *)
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

(* In [after], the environment after, the alias types of [Var x] and of
   [Symbol m] at [k] expand to what [expand_head_of_alias_type] answers
   for [Symbol m] in [tenv]. *)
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

(* A type [ty] that is not an alias of [Var x] expands in the environment
   after as in [tenv], if the aliases of [tenv] do not mention [x]. *)
Definition after_alias_expand_head_other_statement : Prop :=
  ∀ (tenv : Typing_env.t) (x : variable) (k : flambda_kind) (m : symbol)
    (result : Typing_env.add_alias_result) (ty : flambda_type),
    Typing_env.add_alias tenv (Var x) (Symbol m) = Some (Ok result) ->
    (* CR-someday mshinwell: The premise on [aliases_mention] leaves out a
       [tenv] whose aliases mention [x]. There the operation can make
       another alias of [x] an alias of [m], and the expansion of [ty] can
       change. *)
    ~ aliases_mention (Typing_env.aliases tenv) (Name_var x) ->
    get_alias_opt ty <> Some (Var x) ->
    expand_head (env_after_alias_to_symbol result x k m) ty
    = expand_head tenv ty.
