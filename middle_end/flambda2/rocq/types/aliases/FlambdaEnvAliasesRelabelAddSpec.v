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


(* The order of the aliases of the typing environment, and an alias
   added, under a renaming of symbols and code ids.

   FlambdaEnvAliasesRelabelSpec.v has the action of a renaming of
   symbols and code ids (FlambdaStaticNamesSpec.static_renaming) on
   the structure of aliases ([relabel_aliases]), on the map of binding
   times ([relabel_binding_times]) and on the resolver, a function
   that gives a binding time and a name mode for a name
   ([relabel_resolver]). This file states that four functions commute
   with the action: the test of equality of two simples, the order of
   two simples, the function that selects a simple at a name mode, and
   the function that adds an alias.
   FlambdaEnvAliasesRenamingSpec.v states the same laws of a
   renaming of variables ([rename_simple_equal_statement],
   [rename_defined_earlier_statement],
   [rename_canonical_at_mode_statement], [rename_add_statement]).

   What is stated, in this order, each with no premise.
   - The test of equality of two simples answers, of the two simples
     relabelled, what it answers of the two simples.
   - The order that chooses the canonical element
     ([Aliases.defined_earlier]) answers, of two simples relabelled,
     with the map of binding times and the resolver relabelled, what
     it answers of the two simples with the map and the resolver.
   - [Aliases.get_canonical_element_exn] of the structure relabelled
     and a simple relabelled, with the map and the resolver
     relabelled, at the same two name modes and the same least binding
     time, answers none where [Aliases.get_canonical_element_exn] of
     the structure and the simple answers none, and the simple that it
     answers, relabelled, where it answers one.
   - [Aliases.add] of the structure relabelled and two simples
     relabelled, with the map and the resolver relabelled, answers
     what [Aliases.add] answers of the structure and the two simples,
     relabelled: none where it answers none, bottom where it answers
     bottom, and the result relabelled ([relabel_add_result]) where it
     answers a result.
   The proofs are in FlambdaEnvAliasesRelabelAddProofs.v. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaMapSpec
  FlambdaSemanticsSpec FlambdaNominalSpec FlambdaStaticNamesSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeRenameSpec FlambdaTypeRelabelSpec FlambdaBindingTime
  FlambdaEnvAliases FlambdaEnvAliasesSpec FlambdaEnvAliasesRenamingSpec
  FlambdaEnvAliasesRelabelSpec.
Import ListNotations.

(* ======================================================================== *)
(* The test of equality and the order                                       *)
(* ======================================================================== *)

(* The test of equality of two simples answers, of the two simples
   relabelled, what it answers of the two simples. *)
Definition relabel_simple_equal_statement : Prop :=
  ∀ (r : static_renaming) (s s' : simple),
    simple_equal (relabel_simple r s) (relabel_simple r s') = simple_equal s s'.

(* The order answers, of two simples relabelled, with the map of
   binding times and the resolver relabelled, what it answers of the
   two simples with the map and the resolver. *)
Definition relabel_defined_earlier_statement : Prop :=
  ∀ (A : Type) (r : static_renaming)
    (binding_time_resolver : name -> Binding_time.With_name_mode.t)
    (binding_times_and_modes
      : Keyed.finite_map name (A * Binding_time.With_name_mode.t))
    (e e' : simple),
    Aliases.defined_earlier (relabel_resolver r binding_time_resolver)
      (relabel_binding_times r binding_times_and_modes) (relabel_simple r e)
      (relabel_simple r e')
    = Aliases.defined_earlier binding_time_resolver binding_times_and_modes
        e e'.

(* ======================================================================== *)
(* The simple selected at a name mode                                       *)
(* ======================================================================== *)

(* [Aliases.get_canonical_element_exn] of the structure relabelled and
   a simple relabelled, with the map of binding times and the resolver
   relabelled, at the same two name modes and the same least binding
   time: it answers none where [Aliases.get_canonical_element_exn] of
   the structure and the simple answers none, and the simple that it
   answers, relabelled, where it answers one. *)
Definition relabel_canonical_at_mode_statement : Prop :=
  ∀ (A : Type) (r : static_renaming)
    (binding_time_resolver : name -> Binding_time.With_name_mode.t)
    (binding_times_and_modes
      : Keyed.finite_map name (A * Binding_time.With_name_mode.t))
    (t : Aliases.t) (element : simple)
    (elt_name_mode min_name_mode : Name_mode.t)
    (min_binding_time : Binding_time.t),
    Aliases.get_canonical_element_exn
      (relabel_resolver r binding_time_resolver)
      (relabel_binding_times r binding_times_and_modes) (relabel_aliases r t)
      (relabel_simple r element) elt_name_mode min_name_mode min_binding_time
    = option_map (relabel_simple r)
        (Aliases.get_canonical_element_exn binding_time_resolver
           binding_times_and_modes t element elt_name_mode min_name_mode
           min_binding_time).

(* ======================================================================== *)
(* An alias added                                                           *)
(* ======================================================================== *)

(* The result of [Aliases.add], relabelled: the structure, the name
   that is demoted and the canonical element are each relabelled. *)
Definition relabel_add_result (r : static_renaming)
    (result : Aliases.add_result) : Aliases.add_result :=
  Aliases.make_add_result
    (relabel_aliases r (Aliases.add_result_t result))
    (relabel_name r (Aliases.demoted_name result))
    (relabel_simple r (Aliases.canonical_element result)).

(* [Aliases.add] of the structure relabelled and two simples
   relabelled, with the map of binding times and the resolver
   relabelled: it answers none where [Aliases.add] of the structure
   and the two simples answers none, bottom where that answers bottom,
   and the result relabelled where that answers a result. *)
Definition relabel_add_statement : Prop :=
  ∀ (A : Type) (r : static_renaming)
    (binding_time_resolver : name -> Binding_time.With_name_mode.t)
    (binding_times_and_modes
      : Keyed.finite_map name (A * Binding_time.With_name_mode.t))
    (t : Aliases.t) (canonical_element1 canonical_element2 : simple),
    Aliases.add (relabel_resolver r binding_time_resolver)
      (relabel_binding_times r binding_times_and_modes) (relabel_aliases r t)
      (relabel_simple r canonical_element1)
      (relabel_simple r canonical_element2)
    = match
        Aliases.add binding_time_resolver binding_times_and_modes t
          canonical_element1 canonical_element2
      with
      | None => None
      | Some Or_bottom.Bottom => Some Or_bottom.Bottom
      | Some (Or_bottom.Ok result) =>
        Some (Or_bottom.Ok (relabel_add_result r result))
      end.
