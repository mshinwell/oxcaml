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


(* Four functions on aliases commute with a renaming of symbols and code ids.

   FlambdaEnvAliasesRelabelSpec.v defines how a renaming of symbols and code
   ids ([static_renaming], FlambdaStaticNamesSpec.v) relabels the structure of
   aliases ([relabel_aliases]), the map of binding times
   ([relabel_binding_times]) and the resolver, a function that gives a
   binding time and a name mode for a name ([relabel_resolver]). The
   statements here say that relabelling the arguments of [simple_equal],
   [Aliases.defined_earlier], [Aliases.get_canonical_element_exn] or
   [Aliases.add] leaves the answer the same, or relabels it.

   FlambdaEnvAliasesRenamingSpec.v states the same laws for a renaming of
   variables, for example [rename_add_statement]. The proofs are in
   FlambdaEnvAliasesRelabelAddProofs.v. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaContainerTypesSpec
  FlambdaSemanticsSpec FlambdaNominalSpec FlambdaStaticNamesSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeRenameSpec FlambdaTypeRelabelSpec FlambdaBindingTime
  FlambdaEnvAliases FlambdaEnvAliasesSpec FlambdaEnvAliasesRenamingSpec
  FlambdaEnvAliasesRelabelSpec.
Import ListNotations.

(* ======================================================================== *)
(* The test of equality and the order                                       *)
(* ======================================================================== *)

(* Relabelling both simples leaves the answer of [simple_equal] the same. *)
Definition relabel_simple_equal_statement : Prop :=
  ∀ (r : static_renaming) (s s' : simple),
    simple_equal (relabel_simple r s) (relabel_simple r s') = simple_equal s s'.

(* Relabelling both simples, the map of binding times and the resolver
   leaves the answer of [Aliases.defined_earlier], the order that chooses the
   canonical element, the same. *)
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

(* With the structure, the simple, the map of binding times and the
   resolver relabelled, [Aliases.get_canonical_element_exn] gives its answer
   for the originals, relabelled. *)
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

(* The result of [Aliases.add] with its structure, its demoted name and its
   canonical element relabelled. *)
Definition relabel_add_result (r : static_renaming)
    (result : Aliases.add_result) : Aliases.add_result :=
  Aliases.make_add_result
    (relabel_aliases r (Aliases.add_result_t result))
    (relabel_name r (Aliases.demoted_name result))
    (relabel_simple r (Aliases.canonical_element result)).

(* With the structure, both simples, the map of binding times and the
   resolver relabelled, [Aliases.add] answers none or bottom where it does so
   for the originals, and otherwise its result for them, relabelled. *)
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
