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

   A candidate at a name mode is an alias recorded at that mode that still
   has it in the given scope, unless the mode is [In_types]; see
   [alias_candidate] in FlambdaEnvAliasesSpec.v. If the canonical element
   cannot be used at the requested mode, [Aliases.get_canonical_element_exn]
   looks for a candidate. It returns [None] if no mode at least the
   requested one has a candidate. Otherwise it uses the least such mode
   with a candidate and returns a name that no candidate there precedes in
   [Aliases.name_defined_earlier] ([earliest_alias_statement]). Two
   candidates tie when neither precedes the other. When several tie for
   earliest, the model returns the first of them in its list; the compiler
   uses [Name.compare].

   This file states that the answer is fixed where no two candidates at
   that mode tie, and gives a condition on symbols and binding times for
   that. The proofs are in FlambdaEnvAliasesEarliestUniqueProofs.v. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaContainerTypesSpec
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

(* Suppose the canonical element cannot be used at [min_name_mode]. Let [n] be
   an earliest candidate at [order], the least mode at least [min_name_mode]
   with a candidate. If no two candidates at [order] tie, the function
   returns [n]. *)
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

(* If at most one candidate at [order] is a symbol, and different
   variables among them have different binding times in the map
   ([binding_time_in]), no two candidates at [order] tie. *)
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
