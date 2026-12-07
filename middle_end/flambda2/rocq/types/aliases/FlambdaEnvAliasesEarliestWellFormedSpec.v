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



(* What the invariant of a structure of aliases gives about its earliest alias.

   If the canonical element of a simple cannot be used at the name mode
   asked for, any alias that [Aliases.get_canonical_element_exn] answers
   is a candidate ([alias_candidate], FlambdaEnvAliasesSpec.v) at the
   least name mode that is at least the one asked for and has a
   candidate, and no candidate at that name mode is earlier than it. If
   no two different candidates there are equally early, the answer is
   fixed ([no_two_equally_early], FlambdaEnvAliasesEarliestUniqueSpec.v).
   This file states how much of that premise the invariant gives.

   Two parts of the invariant are used here. A name is demoted only to
   a canonical element, and the aliases listed for each element are
   exactly the names demoted to it ([aliases_consistent]). Each element
   is earlier than every name demoted to it ([canonical_elements_earliest]).
   The first and third statements assume
   [given_mode_computed_if_canonical]. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaContainerTypesSpec
  FlambdaSemanticsSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar FlambdaBindingTime
  FlambdaEnvAliases FlambdaEnvAliasesSpec FlambdaEnvAliasesEarliestUniqueSpec.
Import ListNotations.

(* ======================================================================== *)
(* The name mode given for a canonical simple                               *)
(* ======================================================================== *)

(* If [element] is canonical, the name mode given for it is
   [Aliases.compute_name_mode] of it in the scope given. For a simple
   that is not canonical, [Aliases.get_canonical_element_exn] computes
   the name mode of its canonical element itself ([canonical_name_mode],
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

(* A canonical element that is a constant or a symbol is the answer, at
   every name mode asked for. *)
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

(* In a structure with [aliases_consistent] and
   [canonical_elements_earliest], no symbol is a candidate among the
   aliases of a variable, at any name mode and in any scope. *)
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

(* Assume [aliases_consistent], [canonical_elements_earliest] and
   [given_mode_computed_if_canonical]. If the canonical element cannot
   be used at [min_name_mode] and distinct candidate variables at [order]
   have distinct binding times in the map, no two distinct candidates at
   [order] are equally early. The invariant
   ([aliases_well_formed], FlambdaEnvAliasesSpec.v) does not give this
   last premise: in the structures of
   [earliest_variable_of_variable_depends_on_order_statement]
   (FlambdaEnvAliasesOrderExampleSpec.v), which have the invariant, two
   candidate variables share a binding time. *)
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
