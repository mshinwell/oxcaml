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



(* This file states what the lookups of a typing environment answer
   after a variable is made an alias of a symbol.

   Let [result] be the result that [Typing_env.add_alias] answers for
   [Var x] and [Symbol m] in an environment [tenv]. The environment of
   this file is what [Typing_env.replace_equation] answers for the
   typing environment of [result], [Name_var x] and
   [alias_type_of k (Symbol m)], the alias type of the symbol [m] at
   the kind [k]. The file names it
   [env_after_alias_to_symbol result x k m]. The statements say what
   the lookups answer at it, from what they answer at [tenv]. Where
   the map from names to types has no entry for [x], the call records
   the equation in the current level and makes no entry in the map.

   FlambdaMeetEnvAliasStepSpec.v and FlambdaMeetEnvAliasOfBlockSpec.v
   state, under their premises, that the equation which makes a
   variable an alias of a symbol answers this environment. The
   statements of this file do not have those premises: [tenv] is any
   environment, and nothing is asked of how [x] is defined in it.
   Some statements ask that the map from names to types of [tenv] has
   an entry for [x]; the environment in which [x] has just been
   defined is a case.

   - The result. In [result] the name demoted is [x] and the
     canonical element is [Symbol m]: in the order that chooses the
     canonical element, a symbol is earlier than every variable.
   - The fields. The aliases of the environment after are those of
     the typing environment of [result]. Its defined symbols, its
     code age relation, its earlier levels, its next binding time,
     its least binding time and its bottom flag are those of [tenv].
   - A name other than [x]. The lookup in the map from names to types
     answers as in [tenv]: the same entry, or no entry in both.
     [Typing_env.find] answers as in [tenv], with every kind expected
     or with none.
   - The variable [x]. If the map of [tenv] has an entry for [x], the
     map after has an entry for [x] whose type is
     [alias_type_of k (Symbol m)], with the binding time and the name
     mode of the entry of [tenv]. If also the bottom flag of [tenv]
     is false, [Typing_env.find] answers that type for [x] at the
     kind [k].
   - Membership. [Typing_env.mem], for every name, and
     [Typing_env.mem_simple], for every simple, answer as in [tenv],
     at every least name mode and with none.
   - The lookup in terms. If the map of [tenv] has an entry for [x],
     [Typing_env.type_simple_in_term_exn], asked for [Var x] in the
     environment after, answers the pair of
     [alias_type_of k (Symbol m)] and [Symbol m], at every least name
     mode and with none. If [Typing_env.mem] answers [true] for [x]
     in [tenv] at the normal name mode, [canonical_in_terms]
     (FlambdaTypingEnvRefinementSpec.v) holds of the environment
     after, [Var x] and [Symbol m]: [Var x] is bound there at the
     normal name mode, and the lookup in terms at that mode answers a
     type with [Symbol m].
   - The symbols and the code ids. [symbols_of_typing_env] and
     [code_ids_of_typing_env] (FlambdaEnvStaticNamesSpec.v) list the
     symbols and the code ids that occur in an environment. There are
     two comparisons. The first is with the typing environment of
     [result], for every [result]: a symbol occurs in the environment
     after exactly where it occurs in that environment or is [m], and
     a code id occurs in the environment after exactly where it
     occurs in that environment. The second is with [tenv]: a symbol
     that occurs in the environment after occurs in [tenv] or is [m],
     [m] occurs in the environment after, and a code id that occurs
     in the environment after occurs in [tenv]. The second comparison
     has no converse.

   The proofs are in FlambdaTypingEnvAfterAliasProofs.v. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaMapSpec FlambdaNominalSpec FlambdaStaticNamesSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaBindingTime FlambdaCodeAgeRelation FlambdaEnvAliases
  FlambdaEnvAliasesSpec FlambdaTypingEnv FlambdaTypingEnvRefinementSpec
  FlambdaTypeStaticNamesSpec FlambdaEnvStaticNamesSpec.
Import ListNotations.

(* ======================================================================== *)
(* The environment                                                          *)
(* ======================================================================== *)

(* [env_after_alias_to_symbol result x k m] is what
   [Typing_env.replace_equation] answers for the typing environment
   of [result], [Name_var x] and [alias_type_of k (Symbol m)].
   [result] is any result: the definition does not ask that
   [Typing_env.add_alias] answers it. *)
Definition env_after_alias_to_symbol (result : Typing_env.add_alias_result)
    (x : variable) (k : flambda_kind) (m : symbol) : Typing_env.t :=
  Typing_env.replace_equation (Typing_env.add_alias_result_t result)
    (Name_var x) (alias_type_of k (Symbol m)).

(* ======================================================================== *)
(* The result of the alias                                                  *)
(* ======================================================================== *)

(* [Typing_env.add_alias tenv (Var x) (Symbol m)] answers
   [Some (Ok result)]. Then in [result] the name demoted is
   [Name_var x] and the canonical element is [Symbol m]. *)
Definition add_alias_to_symbol_result_statement : Prop :=
  ∀ (tenv : Typing_env.t) (x : variable) (m : symbol)
    (result : Typing_env.add_alias_result),
    Typing_env.add_alias tenv (Var x) (Symbol m) = Some (Ok result) ->
    Typing_env.demoted_name result = Name_var x
    ∧ Typing_env.canonical_element result = Symbol m.

(* ======================================================================== *)
(* The fields                                                               *)
(* ======================================================================== *)

(* [Typing_env.add_alias tenv (Var x) (Symbol m)] answers
   [Some (Ok result)], and [after] is
   [env_after_alias_to_symbol result x k m]. Then the aliases of
   [after] are those of the typing environment of [result]. The
   defined symbols of [after], its code age relation, its earlier
   levels, its next binding time, its least binding time and its
   bottom flag are those of [tenv]. *)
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

(* [Typing_env.add_alias tenv (Var x) (Symbol m)] answers
   [Some (Ok result)], and the name [n] is not [Name_var x]. Then the
   lookup of [n] in the map from names to types of
   [env_after_alias_to_symbol result x k m] answers as in [tenv]: the
   same entry, or no entry in both. [Typing_env.find] answers for [n]
   as in [tenv], with every kind expected and with none. *)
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

(* [Typing_env.add_alias tenv (Var x) (Symbol m)] answers
   [Some (Ok result)], and the map from names to types of [tenv] has
   the entry [(ty, binding_time_and_mode)] for [Name_var x]. Then the
   map of [env_after_alias_to_symbol result x k m] has the entry
   [(alias_type_of k (Symbol m), binding_time_and_mode)] for
   [Name_var x]. *)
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

(* [Typing_env.add_alias tenv (Var x) (Symbol m)] answers
   [Some (Ok result)], the bottom flag of [tenv] is false, and the map
   from names to types of [tenv] has an entry for [Name_var x]. Then
   [Typing_env.find], in [env_after_alias_to_symbol result x k m],
   answers [Some (alias_type_of k (Symbol m))] for [Name_var x] at the
   kind [k]. *)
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

(* [Typing_env.add_alias tenv (Var x) (Symbol m)] answers
   [Some (Ok result)]. Then [Typing_env.mem], for every name, answers
   at [env_after_alias_to_symbol result x k m] as at [tenv], at every
   least name mode and with none. [Typing_env.mem_simple], for every
   simple, does the same. *)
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

(* [Typing_env.add_alias tenv (Var x) (Symbol m)] answers
   [Some (Ok result)]. The map from names to types of [tenv] has an
   entry for [Name_var x]. Then [Typing_env.type_simple_in_term_exn],
   asked for [Var x] in [env_after_alias_to_symbol result x k m],
   answers [Some (Some (alias_type_of k (Symbol m), Symbol m))], at
   every least name mode and with none. *)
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

(* [Typing_env.add_alias tenv (Var x) (Symbol m)] answers
   [Some (Ok result)]. [Typing_env.mem] answers [true] for
   [Name_var x] in [tenv] at the normal name mode. Then
   [canonical_in_terms] holds of
   [env_after_alias_to_symbol result x k m], [Var x] and [Symbol m]. *)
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

(* [result] is any result, and [after] is
   [env_after_alias_to_symbol result x k m]. A symbol is among the
   symbols of [after] exactly where it is among the symbols of the
   typing environment of [result] or is [m]. A code id is among the
   code ids of [after] exactly where it is among the code ids of the
   typing environment of [result]. *)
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

(* [Typing_env.add_alias tenv (Var x) (Symbol m)] answers
   [Some (Ok result)], and [after] is
   [env_after_alias_to_symbol result x k m]. Then every symbol of
   [after] is among the symbols of [tenv] or is [m]. The symbol [m]
   is among the symbols of [after]. Every code id of [after] is among
   the code ids of [tenv]. *)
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
