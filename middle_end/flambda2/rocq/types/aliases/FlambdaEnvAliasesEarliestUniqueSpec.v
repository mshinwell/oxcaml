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



(* Where the earliest alias does not depend on the order of a list.

   [Aliases.get_canonical_element_exn] is given a simple, a name mode
   for it, a name mode asked for and a scope. It tests whether the
   canonical element of the simple may be used at the name mode asked
   for. For that test it takes the name mode given, if the simple is
   canonical, and computes the name mode of the canonical element if
   not ([canonical_name_mode], FlambdaEnvAliasesSpec.v). If the
   canonical element may be used, the function answers it. If not, it
   looks for an alias, and it answers [None] if it finds none.

   A name is a candidate at a name mode ([alias_candidate],
   FlambdaEnvAliasesSpec.v) where the structure lists it among the
   aliases of the canonical element with that name mode and, unless
   that name mode is [In_types], the name still has that name mode in
   the scope given. The function selects one name mode: the least of
   the name modes that are at least the one asked for and that have a
   candidate. An alias that it answers is a candidate at the selected
   name mode, and no candidate there is earlier than it
   ([earliest_alias_statement], FlambdaEnvAliasesSpec.v). Two
   candidates are equally early where neither is earlier than the
   other in the order [Aliases.name_defined_earlier]. Two symbols are
   equally early. Two variables are equally early where they have the
   same binding time in the map ([binding_time_in],
   FlambdaEnvAliasesSpec.v) and the resolver gives them the same
   binding time. Of the earliest candidates at the selected name mode
   the model answers the first in the order of its list.
   FlambdaEnvAliasesSpec.v describes what the compiler does there.

   This file states where the answer does not depend on the order of
   the list.
   - [no_two_equally_early]: of every two different candidates at one
     name mode, one is earlier than the other.
   - [earliest_alias_determined_statement]: the canonical element may
     not be used at the name mode asked for; a name mode is the least
     of those that are at least the one asked for and that have a
     candidate; a name is a candidate at that name mode, and no
     candidate there is earlier than it; and no two different
     candidates there are equally early. Then the function answers
     the name.
   - [no_two_equally_early_by_times_statement]: a condition that gives
     [no_two_equally_early] at a name mode. At most one of the
     candidates there is a symbol, and every two different variables
     among them have different binding times in the map.
   The proofs are in FlambdaEnvAliasesEarliestUniqueProofs.v. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaMapSpec
  FlambdaSemanticsSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar FlambdaBindingTime
  FlambdaEnvAliases FlambdaEnvAliasesSpec.
Import ListNotations.

(* ======================================================================== *)
(* No two aliases equally early                                             *)
(* ======================================================================== *)

(* Of every two different candidates at the name mode [order], among
   the aliases of [canonical_element], one is earlier than the
   other. *)
Definition no_two_equally_early {A : Type}
    (binding_time_resolver : name -> Binding_time.With_name_mode.t)
    (binding_times_and_modes
      : Keyed.finite_map name (A * Binding_time.With_name_mode.t))
    (t : Aliases.t) (canonical_element : simple)
    (min_binding_time : Binding_time.t) (order : Name_mode.t) : Prop :=
  ∀ n n' : name,
    alias_candidate binding_times_and_modes t canonical_element
      min_binding_time order n ->
    alias_candidate binding_times_and_modes t canonical_element
      min_binding_time order n' ->
    n ≠ n' ->
    Aliases.name_defined_earlier binding_time_resolver
      binding_times_and_modes n n'
    = true
    ∨ Aliases.name_defined_earlier binding_time_resolver
        binding_times_and_modes n' n
      = true.

(* ======================================================================== *)
(* The answer is fixed                                                      *)
(* ======================================================================== *)

(* The name mode that the function takes the canonical element of
   [element] to have ([canonical_name_mode]) is not at least
   [min_name_mode]. Among the name modes that are at least
   [min_name_mode] and that have a candidate, [order] is the least.
   The name [n] is a candidate at [order], and no candidate at [order]
   is earlier than [n]. No two different candidates at [order] are
   equally early. Then [Aliases.get_canonical_element_exn] answers
   [n]. *)
Definition earliest_alias_determined_statement : Prop :=
  ∀ (A : Type) (binding_time_resolver : name -> Binding_time.With_name_mode.t)
    (binding_times_and_modes
      : Keyed.finite_map name (A * Binding_time.With_name_mode.t))
    (t : Aliases.t) (element : simple)
    (elt_name_mode min_name_mode : Name_mode.t)
    (min_binding_time : Binding_time.t) (n : name) (order : Name_mode.t),
    ~ name_mode_at_least
        (canonical_name_mode binding_times_and_modes t element elt_name_mode
           min_binding_time)
        min_name_mode ->
    no_two_equally_early binding_time_resolver binding_times_and_modes t
      (canonical_element_of t element) min_binding_time order ->
    name_mode_at_least order min_name_mode ->
    alias_candidate binding_times_and_modes t (canonical_element_of t element)
      min_binding_time order n ->
    (∀ (n' : name) (order' : Name_mode.t),
       name_mode_at_least order' min_name_mode ->
       alias_candidate binding_times_and_modes t
         (canonical_element_of t element) min_binding_time order' n' ->
       name_mode_at_least order' order
       ∧ (order' = order ->
          Aliases.name_defined_earlier binding_time_resolver
            binding_times_and_modes n' n
          = false)) ->
    Aliases.get_canonical_element_exn binding_time_resolver
      binding_times_and_modes t element elt_name_mode min_name_mode
      min_binding_time
    = Some (simple_of_name n).

(* ======================================================================== *)
(* A condition on symbols and binding times                                 *)
(* ======================================================================== *)

(* At most one of the candidates at [order] is a symbol, and every two
   different variables among them have different binding times in the
   map. The binding time of a variable in the map is that of its
   entry, or that of the variables of another compilation unit if the
   map has no entry for it ([binding_time_in],
   FlambdaEnvAliasesSpec.v). Then no two candidates at [order] are
   equally early. *)
Definition no_two_equally_early_by_times_statement : Prop :=
  ∀ (A : Type) (binding_time_resolver : name -> Binding_time.With_name_mode.t)
    (binding_times_and_modes
      : Keyed.finite_map name (A * Binding_time.With_name_mode.t))
    (t : Aliases.t) (canonical_element : simple)
    (min_binding_time : Binding_time.t) (order : Name_mode.t),
    (∀ s s' : symbol,
       alias_candidate binding_times_and_modes t canonical_element
         min_binding_time order (Name_symbol s) ->
       alias_candidate binding_times_and_modes t canonical_element
         min_binding_time order (Name_symbol s') ->
       s = s') ->
    (∀ x x' : variable,
       alias_candidate binding_times_and_modes t canonical_element
         min_binding_time order (Name_var x) ->
       alias_candidate binding_times_and_modes t canonical_element
         min_binding_time order (Name_var x') ->
       x ≠ x' ->
       binding_time_in binding_times_and_modes x
       ≠ binding_time_in binding_times_and_modes x') ->
    no_two_equally_early binding_time_resolver binding_times_and_modes t
      canonical_element min_binding_time order.
