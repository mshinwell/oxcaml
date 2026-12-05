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



(* The earliest alias in a structure of aliases that has its invariant.

   FlambdaEnvAliasesEarliestUniqueSpec.v describes
   [Aliases.get_canonical_element_exn] and the candidates at a name
   mode. Where the canonical element may not be used at the name mode
   asked for, the alias answered is fixed if no two different
   candidates are equally early ([no_two_equally_early]) at one name
   mode: the least of the name modes that are at least the one asked
   for and that have a candidate. This file states how much of that
   premise the invariant of the structure gives.

   The first statement and the third have a premise on the name mode
   that the function is given for the simple
   ([given_mode_computed_if_canonical]): if the simple is canonical,
   the name mode given is [Aliases.compute_name_mode] of it in the
   scope given. That function gives a constant and a symbol the name
   mode [Normal]. It gives a variable the name mode of its entry in
   the map, or that of the variables of another compilation unit if
   the map has no entry for it. In the place of that name mode it
   gives [In_types] to a variable whose binding time is at least
   [Binding_time.earliest_var] and is before the binding time of the
   scope given.

   - [canonical_constant_or_symbol_answered_statement]: under that
     premise, where the canonical element of the simple is a constant
     or a symbol, the function answers it, at every name mode asked
     for. The invariant of the structure is not a premise.
   - [no_symbol_candidate_of_variable_statement]. Take a structure in
     which a name is demoted only to a canonical element, the names
     listed among the aliases of an element are exactly the names
     demoted to it ([aliases_consistent], FlambdaEnvAliasesSpec.v),
     and every element is earlier than each name demoted to it
     ([canonical_elements_earliest]). In it no symbol is a candidate
     among the aliases of a variable, at any name mode and in any
     scope. This statement has no premise on a name mode given.
   - [no_two_equally_early_distinct_times_statement]: in such a
     structure, under the premise on the name mode given, where the
     canonical element of the simple may not be used at the name mode
     asked for, no two candidates at a name mode are equally early if
     every two different variables that are candidates there have
     different binding times in the map ([binding_time_in],
     FlambdaEnvAliasesSpec.v). The invariant alone does not give
     that: FlambdaEnvAliasesOrderExampleSpec.v has a structure with
     the invariant in which two variables have one binding time and
     the answer depends on the order of a list.
   The proofs are in FlambdaEnvAliasesEarliestWellFormedProofs.v. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaMapSpec
  FlambdaSemanticsSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar FlambdaBindingTime
  FlambdaEnvAliases FlambdaEnvAliasesSpec FlambdaEnvAliasesEarliestUniqueSpec.
Import ListNotations.

(* ======================================================================== *)
(* The name mode given for a canonical simple                               *)
(* ======================================================================== *)

(* If [element] is canonical, the name mode given for it is
   [Aliases.compute_name_mode] of it in the scope given. Nothing is
   asked of the name mode given for a simple that is not canonical:
   for such a simple the function takes the name mode of the canonical
   element from the map ([canonical_name_mode],
   FlambdaEnvAliasesSpec.v). *)
Definition given_mode_computed_if_canonical {A : Type}
    (binding_times_and_modes
      : Keyed.finite_map name (A * Binding_time.With_name_mode.t))
    (t : Aliases.t) (element : simple) (elt_name_mode : Name_mode.t)
    (min_binding_time : Binding_time.t) : Prop :=
  is_canonical t element ->
  elt_name_mode
  = Aliases.compute_name_mode binding_times_and_modes element
      min_binding_time.

(* ======================================================================== *)
(* A canonical element that is a constant or a symbol                       *)
(* ======================================================================== *)

(* If [element] is canonical, the name mode given for it is the one
   computed ([given_mode_computed_if_canonical]). The canonical
   element of [element] is a constant or a symbol. Then
   [Aliases.get_canonical_element_exn] answers the canonical element,
   at every name mode asked for. *)
Definition canonical_constant_or_symbol_answered_statement : Prop :=
  ∀ (A : Type) (binding_time_resolver : name -> Binding_time.With_name_mode.t)
    (binding_times_and_modes
      : Keyed.finite_map name (A * Binding_time.With_name_mode.t))
    (t : Aliases.t) (element : simple)
    (elt_name_mode min_name_mode : Name_mode.t)
    (min_binding_time : Binding_time.t),
    given_mode_computed_if_canonical binding_times_and_modes t element
      elt_name_mode min_binding_time ->
    (∃ c : const, canonical_element_of t element = Const c)
    ∨ (∃ s : symbol, canonical_element_of t element = Symbol s) ->
    Aliases.get_canonical_element_exn binding_time_resolver
      binding_times_and_modes t element elt_name_mode min_name_mode
      min_binding_time
    = Some (canonical_element_of t element).

(* ======================================================================== *)
(* A canonical element that is a variable                                   *)
(* ======================================================================== *)

(* In the structure a name is demoted only to a canonical element, the
   names listed among the aliases of an element are exactly the names
   demoted to it, and every element is earlier than each name demoted
   to it. Then no symbol is a candidate among the aliases of a
   variable, at any name mode and in any scope. *)
Definition no_symbol_candidate_of_variable_statement : Prop :=
  ∀ (A : Type) (binding_time_resolver : name -> Binding_time.With_name_mode.t)
    (binding_times_and_modes
      : Keyed.finite_map name (A * Binding_time.With_name_mode.t))
    (t : Aliases.t) (x : variable) (min_binding_time : Binding_time.t)
    (order : Name_mode.t) (s : symbol),
    aliases_consistent t ->
    canonical_elements_earliest binding_time_resolver binding_times_and_modes
      t ->
    ~ alias_candidate binding_times_and_modes t (Var x) min_binding_time
        order (Name_symbol s).

(* ======================================================================== *)
(* No two candidates equally early                                          *)
(* ======================================================================== *)

(* The structure is as in the statement above. If [element] is
   canonical, the name mode given for it is the one computed. The name
   mode that the function takes the canonical element of [element] to
   have ([canonical_name_mode]) is not at least [min_name_mode]. Every
   two different variables that are candidates at [order] have
   different binding times in the map. Then no two candidates at
   [order] are equally early. The statement is for every [order]. *)
Definition no_two_equally_early_distinct_times_statement : Prop :=
  ∀ (A : Type) (binding_time_resolver : name -> Binding_time.With_name_mode.t)
    (binding_times_and_modes
      : Keyed.finite_map name (A * Binding_time.With_name_mode.t))
    (t : Aliases.t) (element : simple)
    (elt_name_mode min_name_mode : Name_mode.t)
    (min_binding_time : Binding_time.t) (order : Name_mode.t),
    aliases_consistent t ->
    canonical_elements_earliest binding_time_resolver binding_times_and_modes
      t ->
    given_mode_computed_if_canonical binding_times_and_modes t element
      elt_name_mode min_binding_time ->
    ~ name_mode_at_least
        (canonical_name_mode binding_times_and_modes t element elt_name_mode
           min_binding_time)
        min_name_mode ->
    (∀ x x' : variable,
       alias_candidate binding_times_and_modes t
         (canonical_element_of t element) min_binding_time order
         (Name_var x) ->
       alias_candidate binding_times_and_modes t
         (canonical_element_of t element) min_binding_time order
         (Name_var x') ->
       x ≠ x' ->
       binding_time_in binding_times_and_modes x
       ≠ binding_time_in binding_times_and_modes x') ->
    no_two_equally_early binding_time_resolver binding_times_and_modes t
      (canonical_element_of t element) min_binding_time order.
