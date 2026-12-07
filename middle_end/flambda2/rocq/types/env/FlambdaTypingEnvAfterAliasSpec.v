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



(* This file describes lookups after a variable becomes an alias of a symbol.

   [env_after_alias_to_symbol result x k m] is what
   [Typing_env.replace_equation] answers when it gives [x] the type
   [alias_type_of k (Symbol m)], the alias type of the symbol [m] at the
   kind [k], in the typing environment of [result]. The statements take
   [result] to be what [Typing_env.add_alias] answers for [Var x] and
   [Symbol m] in an environment [tenv], except
   [after_alias_static_names_statement], which is for every [result]. They
   compare what the lookups answer in the environment after with what they
   answer in [tenv]. Where the map from names to types has no entry for
   [x], [Typing_env.replace_equation] records the equation in the current
   level and makes no entry in the map.

   FlambdaMeetEnvAliasStepSpec.v and FlambdaMeetEnvAliasOfBlockSpec.v
   state, under their premises, that adding the equation that makes a
   variable an alias of a symbol gives this environment.

   The proofs are in FlambdaTypingEnvAfterAliasProofs.v. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaContainerTypesSpec FlambdaNominalSpec FlambdaStaticNamesSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaBindingTime FlambdaCodeAgeRelation FlambdaEnvAliases
  FlambdaEnvAliasesSpec FlambdaTypingEnv FlambdaTypingEnvRefinementSpec
  FlambdaTypeStaticNamesSpec FlambdaEnvStaticNamesSpec.
Import ListNotations.

(* ======================================================================== *)
(* The environment                                                          *)
(* ======================================================================== *)

(* The environment after the alias: in the typing environment of [result],
   [x] is given the alias type of [m] at the kind [k]. *)
Definition env_after_alias_to_symbol (result : Typing_env.add_alias_result)
    (x : variable) (k : flambda_kind) (m : symbol) : Typing_env.t :=
  Typing_env.replace_equation (Typing_env.add_alias_result_t result)
    (Name_var x) (alias_type_of k (Symbol m)).

(* ======================================================================== *)
(* The result of the alias                                                  *)
(* ======================================================================== *)

(* In the result, [x] is the demoted name and [Symbol m] is the canonical
   element: in the order that chooses the canonical element, a symbol comes
   before every variable. *)
Definition add_alias_to_symbol_result_statement : Prop :=
  ∀ (tenv : Typing_env.t) (x : variable) (m : symbol)
    (result : Typing_env.add_alias_result),
    Typing_env.add_alias tenv (Var x) (Symbol m) = Some (Ok result) ->
    Typing_env.demoted_name result = Name_var x
    ∧ Typing_env.canonical_element result = Symbol m.

(* ======================================================================== *)
(* The fields                                                               *)
(* ======================================================================== *)

(* The environment after has the aliases of the typing environment of
   [result]; its other fields named here are those of [tenv]. *)
Definition after_alias_fields_statement : Prop :=
  ∀ (tenv : Typing_env.t) (x : variable) (k : flambda_kind) (m : symbol)
    (result : Typing_env.add_alias_result),
    Typing_env.add_alias tenv (Var x) (Symbol m) = Some (Ok result) ->
    let after := env_after_alias_to_symbol result x k m in
    Typing_env.aliases after
    = Typing_env.aliases (Typing_env.add_alias_result_t result)
    ∧ Typing_env.defined_symbols after = Typing_env.defined_symbols tenv
    ∧ Typing_env.code_age_relation after = Typing_env.code_age_relation tenv
    ∧ Typing_env.prev_levels after = Typing_env.prev_levels tenv
    ∧ Typing_env.next_binding_time after = Typing_env.next_binding_time tenv
    ∧ Typing_env.min_binding_time after = Typing_env.min_binding_time tenv
    ∧ Typing_env.is_bottom after = Typing_env.is_bottom tenv.

(* ======================================================================== *)
(* A name other than the variable                                           *)
(* ======================================================================== *)

(* A name other than [x] has the same entry, or none, in the map from names
   to types after as in [tenv], and [Typing_env.find] answers for it as in
   [tenv]. *)
Definition after_alias_other_name_statement : Prop :=
  ∀ (tenv : Typing_env.t) (x : variable) (k : flambda_kind) (m : symbol)
    (result : Typing_env.add_alias_result) (n : name),
    Typing_env.add_alias tenv (Var x) (Symbol m) = Some (Ok result) ->
    n <> Name_var x ->
    let after := env_after_alias_to_symbol result x k m in
    Keyed.lookup name_eqb n (Typing_env.names_to_types after)
    = Keyed.lookup name_eqb n (Typing_env.names_to_types tenv)
    ∧ ∀ kind : option flambda_kind,
        Typing_env.find after n kind = Typing_env.find tenv n kind.

(* ======================================================================== *)
(* The variable                                                             *)
(* ======================================================================== *)

(* If [tenv] has an entry for [x] in its map from names to types, the map
   after gives [x] the alias type of [m], with the binding time and the name
   mode of that entry. *)
Definition after_alias_entry_statement : Prop :=
  ∀ (tenv : Typing_env.t) (x : variable) (k : flambda_kind) (m : symbol)
    (result : Typing_env.add_alias_result) (ty : flambda_type)
    (binding_time_and_mode : Binding_time.With_name_mode.t),
    Typing_env.add_alias tenv (Var x) (Symbol m) = Some (Ok result) ->
    Keyed.lookup name_eqb (Name_var x) (Typing_env.names_to_types tenv)
    = Some (ty, binding_time_and_mode) ->
    Keyed.lookup name_eqb (Name_var x)
      (Typing_env.names_to_types (env_after_alias_to_symbol result x k m))
    = Some (alias_type_of k (Symbol m), binding_time_and_mode).

(* If [tenv] is not bottom and its map has an entry for [x],
   [Typing_env.find] answers the alias type of [m] for [x] at kind [k]. *)
Definition after_alias_find_statement : Prop :=
  ∀ (tenv : Typing_env.t) (x : variable) (k : flambda_kind) (m : symbol)
    (result : Typing_env.add_alias_result),
    Typing_env.add_alias tenv (Var x) (Symbol m) = Some (Ok result) ->
    Typing_env.is_bottom tenv = false ->
    Keyed.lookup name_eqb (Name_var x) (Typing_env.names_to_types tenv)
    <> None ->
    Typing_env.find (env_after_alias_to_symbol result x k m) (Name_var x)
      (Some k)
    = Some (alias_type_of k (Symbol m)).

(* [Typing_env.mem] and [Typing_env.mem_simple] answer as in [tenv]. *)
Definition after_alias_mem_statement : Prop :=
  ∀ (tenv : Typing_env.t) (x : variable) (k : flambda_kind) (m : symbol)
    (result : Typing_env.add_alias_result),
    Typing_env.add_alias tenv (Var x) (Symbol m) = Some (Ok result) ->
    let after := env_after_alias_to_symbol result x k m in
    (∀ (min_name_mode : option Name_mode.t) (n : name),
       Typing_env.mem min_name_mode after n
       = Typing_env.mem min_name_mode tenv n)
    ∧ ∀ (min_name_mode : option Name_mode.t) (s : simple),
        Typing_env.mem_simple min_name_mode after s
        = Typing_env.mem_simple min_name_mode tenv s.

(* ======================================================================== *)
(* The lookup in terms                                                      *)
(* ======================================================================== *)

(* If the map of [tenv] has an entry for [x], the lookup in terms
   ([Typing_env.type_simple_in_term_exn]) after the alias returns the alias
   type of [m] paired with [Symbol m] for [Var x]. *)
Definition after_alias_type_simple_in_term_statement : Prop :=
  ∀ (tenv : Typing_env.t) (x : variable) (k : flambda_kind) (m : symbol)
    (result : Typing_env.add_alias_result)
    (min_name_mode : option Name_mode.t),
    Typing_env.add_alias tenv (Var x) (Symbol m) = Some (Ok result) ->
    Keyed.lookup name_eqb (Name_var x) (Typing_env.names_to_types tenv)
    <> None ->
    Typing_env.type_simple_in_term_exn
      (env_after_alias_to_symbol result x k m) min_name_mode (Var x)
    = Some (Some (alias_type_of k (Symbol m), Symbol m)).

(* If [x] is bound at normal mode in [tenv], [canonical_in_terms]
   (FlambdaTypingEnvRefinementSpec.v) holds after the alias: [x] is still
   bound at that mode, and the lookup in terms at that mode returns a type
   paired with [Symbol m]. *)
Definition after_alias_canonical_in_terms_statement : Prop :=
  ∀ (tenv : Typing_env.t) (x : variable) (k : flambda_kind) (m : symbol)
    (result : Typing_env.add_alias_result),
    Typing_env.add_alias tenv (Var x) (Symbol m) = Some (Ok result) ->
    Typing_env.mem (Some Name_mode.normal) tenv (Name_var x) = true ->
    canonical_in_terms (env_after_alias_to_symbol result x k m) (Var x)
      (Symbol m).

(* ======================================================================== *)
(* The symbols and the code ids                                             *)
(* ======================================================================== *)

(* For every [result], the symbols ([symbols_of_typing_env],
   FlambdaEnvStaticNamesSpec.v) of the environment after are those of the
   typing environment of [result] and [m], and its code ids are those of
   that environment. *)
Definition after_alias_static_names_statement : Prop :=
  ∀ (x : variable) (k : flambda_kind) (m : symbol)
    (result : Typing_env.add_alias_result),
    let after := env_after_alias_to_symbol result x k m in
    (∀ s : symbol,
       s ∈ symbols_of_typing_env after
       <-> s ∈ symbols_of_typing_env (Typing_env.add_alias_result_t result)
           ∨ s = m)
    ∧ ∀ c : code_id,
        c ∈ code_ids_of_typing_env after
        <-> c ∈ code_ids_of_typing_env (Typing_env.add_alias_result_t result).

(* The symbols of the environment after are among those of [tenv] and [m],
   [m] is one of them, and its code ids are among those of [tenv]. *)
Definition after_alias_static_names_of_env_statement : Prop :=
  ∀ (tenv : Typing_env.t) (x : variable) (k : flambda_kind) (m : symbol)
    (result : Typing_env.add_alias_result),
    Typing_env.add_alias tenv (Var x) (Symbol m) = Some (Ok result) ->
    let after := env_after_alias_to_symbol result x k m in
    (∀ s : symbol,
       s ∈ symbols_of_typing_env after ->
       s ∈ symbols_of_typing_env tenv ∨ s = m)
    ∧ m ∈ symbols_of_typing_env after
    ∧ ∀ c : code_id,
        c ∈ code_ids_of_typing_env after -> c ∈ code_ids_of_typing_env tenv.
