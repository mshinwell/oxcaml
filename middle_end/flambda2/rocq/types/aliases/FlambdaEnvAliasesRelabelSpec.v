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


(* Relabelling the symbols in the aliases of a typing environment.

   A renaming of symbols and code ids ([static_renaming],
   FlambdaStaticNamesSpec.v) moves the symbols in a name or a simple; the
   aliases hold no code id. [relabel_aliases] moves each symbol in the three
   maps of the structure [Aliases.t] and keeps the rest. The definitions
   follow their companions for a renaming of variables in
   FlambdaEnvAliasesRenamingSpec.v.

   The invariant of the structure ([aliases_well_formed],
   FlambdaEnvAliasesSpec.v) is stated for a map from names to their binding
   times and name modes and for a resolver, a function from names to the
   same. [relabel_binding_times] and [relabel_resolver] relabel the two.

   The statements say that relabelling has the identity, composition and
   inverse laws of an action, and commutes with [rename_aliases] and with
   [Aliases.get_canonical_ignoring_name_mode]. Relabelling both the structure
   and a name preserves [aliases_mention]; relabelling both the structure and
   the values of the variables preserves [aliases_respected]. Relabelling the
   structure, the map and the resolver together preserves the invariant and
   the answer of the check [Aliases.invariant]. The proofs are in
   FlambdaEnvAliasesRelabelProofs.v. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaContainerTypesSpec
  FlambdaSemanticsSpec FlambdaNominalSpec FlambdaStaticNamesSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaTypeRenameSpec FlambdaTypeRelabelSpec
  FlambdaBindingTime FlambdaEnvAliases FlambdaEnvAliasesSpec
  FlambdaEnvAliasesRenamingSpec.
Import ListNotations.

(* ======================================================================== *)
(* The action                                                               *)
(* ======================================================================== *)

(* The aliases of one canonical element: each name is relabelled and keeps
   its name mode. Both maps of the structure that list aliases hold such a
   map. *)
Definition relabel_aliases_of_canonical_element (r : static_renaming)
    (aliases : Aliases.Aliases_of_canonical_element.t)
    : Aliases.Aliases_of_canonical_element.t :=
  Keyed.map_bindings (relabel_name r) (fun name_mode => name_mode) aliases.

(* Each symbol in the three maps is moved: each demoted name and its
   canonical element, each canonical name and its aliases, and the aliases of
   each constant. Constants are not moved; shadowed bindings are moved too. *)
Definition relabel_aliases (r : static_renaming) (t : Aliases.t)
    : Aliases.t :=
  Aliases.make
    (Keyed.map_bindings (relabel_name r) (relabel_simple r)
       (Aliases.canonical_elements t))
    (Keyed.map_bindings (relabel_name r)
       (relabel_aliases_of_canonical_element r)
       (Aliases.aliases_of_canonical_names t))
    (Keyed.map_values (relabel_aliases_of_canonical_element r)
       (Aliases.aliases_of_consts t)).

(* The keys are relabelled, and each entry stays with its key. *)
Definition relabel_binding_times {A : Type} (r : static_renaming)
    (binding_times_and_modes
      : Keyed.finite_map name (A * Binding_time.With_name_mode.t))
    : Keyed.finite_map name (A * Binding_time.With_name_mode.t) :=
  Keyed.map_bindings (relabel_name r) (fun entry => entry)
    binding_times_and_modes.

(* The resolver relabelled applies the inverse renaming to its argument and
   passes the result to the resolver given. *)
Definition relabel_resolver (r : static_renaming)
    (binding_time_resolver : name -> Binding_time.With_name_mode.t)
    : name -> Binding_time.With_name_mode.t :=
  fun n => binding_time_resolver (relabel_name (inverse_static_renaming r) n).

(* ======================================================================== *)
(* The laws of an action                                                    *)
(* ======================================================================== *)

Definition relabel_aliases_identity_statement : Prop :=
  ∀ t : Aliases.t, relabel_aliases identity_static_renaming t = t.

(* [compose_static_renaming second first] acts as [first], then
   [second]. *)
Definition relabel_aliases_compose_statement : Prop :=
  ∀ (second first : static_renaming) (t : Aliases.t),
    relabel_aliases (compose_static_renaming second first) t
    = relabel_aliases second (relabel_aliases first t).

(* A renaming and its inverse cancel, in either order. *)
Definition relabel_aliases_inverse_statement : Prop :=
  ∀ (r : static_renaming) (t : Aliases.t),
    relabel_aliases (inverse_static_renaming r) (relabel_aliases r t) = t
    ∧ relabel_aliases r (relabel_aliases (inverse_static_renaming r) t) = t.

(* ======================================================================== *)
(* The action commutes with the renaming of variables                       *)
(* ======================================================================== *)

Definition relabel_rename_aliases_statement : Prop :=
  ∀ (r : static_renaming) (rho : renaming) (t : Aliases.t),
    relabel_aliases r (rename_aliases rho t)
    = rename_aliases rho (relabel_aliases r t).

(* ======================================================================== *)
(* What the structure relabelled answers                                    *)
(* ======================================================================== *)

(* The structure relabelled mentions a name relabelled exactly when
   the structure mentions the name. *)
Definition relabel_mentioned_statement : Prop :=
  ∀ (r : static_renaming) (t : Aliases.t) (n : name),
    aliases_mention (relabel_aliases r t) (relabel_name r n)
    <-> aliases_mention t n.

(* Looking up the canonical element of a name relabelled in the structure
   relabelled gives the original canonical element, relabelled. *)
Definition relabel_canonical_statement : Prop :=
  ∀ (r : static_renaming) (t : Aliases.t) (n : name),
    Aliases.get_canonical_ignoring_name_mode (relabel_aliases r t)
      (relabel_name r n)
    = relabel_simple r (Aliases.get_canonical_ignoring_name_mode t n).

(* The values relabelled respect the structure relabelled exactly when the
   values respect the structure. [relabel_env] keeps each variable and
   relabels its value. *)
Definition relabel_respected_statement : Prop :=
  ∀ (r : static_renaming) (t : Aliases.t) (vars : env),
    aliases_respected (relabel_aliases r t) (relabel_env r vars)
    <-> aliases_respected t vars.

(* ======================================================================== *)
(* The invariant                                                            *)
(* ======================================================================== *)

(* The structure relabelled has the invariant, for the map and the
   resolver relabelled, exactly when the structure has it for the map
   and the resolver. *)
Definition relabel_well_formed_statement : Prop :=
  ∀ (A : Type) (r : static_renaming)
    (binding_time_resolver : name -> Binding_time.With_name_mode.t)
    (binding_times_and_modes
      : Keyed.finite_map name (A * Binding_time.With_name_mode.t))
    (t : Aliases.t),
    aliases_well_formed (relabel_resolver r binding_time_resolver)
      (relabel_binding_times r binding_times_and_modes) (relabel_aliases r t)
    <-> aliases_well_formed binding_time_resolver binding_times_and_modes t.

(* Relabelling the structure, the map and the resolver preserves the answer
   of [Aliases.invariant]. The check passes some structures that lack the
   invariant ([invariant_not_consistent_statement]). *)
Definition relabel_invariant_statement : Prop :=
  ∀ (A : Type) (r : static_renaming)
    (binding_time_resolver : name -> Binding_time.With_name_mode.t)
    (binding_times_and_modes
      : Keyed.finite_map name (A * Binding_time.With_name_mode.t))
    (t : Aliases.t),
    Aliases.invariant (relabel_resolver r binding_time_resolver)
      (relabel_binding_times r binding_times_and_modes) (relabel_aliases r t)
    = Aliases.invariant binding_time_resolver binding_times_and_modes t.
