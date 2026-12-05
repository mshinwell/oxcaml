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


(* The action of a renaming of symbols and code ids on the aliases of
   the typing environment.

   A renaming of symbols and code ids
   (FlambdaStaticNamesSpec.static_renaming) moves a symbol where a
   name or a simple is one; the aliases hold no code id.
   [relabel_aliases r t] moves each symbol of the structure [t], in
   its three maps, and keeps the variables, the constants, the name
   modes and the order of the bindings. A name is moved by
   FlambdaTypeRelabelSpec.relabel_name and a simple by
   FlambdaStaticNamesSpec.relabel_simple.
   FlambdaEnvAliasesRenamingSpec.rename_aliases is the action of a
   renaming of variables, and the four definitions here follow their
   companions there.

   The invariant of the structure is for a typing environment, of
   which it takes two things: a map from names to their binding times
   and name modes, and a function from names to binding times and name
   modes (the resolver). The order of two names reads the map, with
   Binding_time.imported_variables for a variable that the map does
   not have, and asks the resolver where two distinct variables have
   the same binding time. [relabel_binding_times] moves the keys of
   the map and keeps the entries. [relabel_resolver] answers, at a
   name relabelled, what the resolver given answers at the name.

   What is stated, in this order, each with no premise.
   - The laws of an action: the renaming that moves nothing leaves the
     structure as it is; [compose_static_renaming second first] acts
     as [first], then [second]; a renaming and its inverse cancel, in
     either order.
   - The action commutes with [rename_aliases].
   - The structure relabelled mentions a name relabelled
     (FlambdaEnvAliasesSpec.aliases_mention) exactly when the
     structure mentions the name.
   - The action commutes with
     [Aliases.get_canonical_ignoring_name_mode].
   - The values of the variables, relabelled
     (FlambdaStaticNamesSpec.relabel_env, which keeps each variable
     and relabels its value), respect the structure relabelled exactly
     when the values respect the structure
     (FlambdaEnvAliasesSpec.aliases_respected).
   - The structure relabelled has the invariant
     (FlambdaEnvAliasesSpec.aliases_well_formed), for the map and the
     resolver relabelled, exactly when the structure has it for the
     map and the resolver. The test [Aliases.invariant], which does
     not decide the invariant, answers the same of the two.
   The proofs are in FlambdaEnvAliasesRelabelProofs.v. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaMapSpec
  FlambdaSemanticsSpec FlambdaNominalSpec FlambdaStaticNamesSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaTypeRenameSpec FlambdaTypeRelabelSpec
  FlambdaBindingTime FlambdaEnvAliases FlambdaEnvAliasesSpec
  FlambdaEnvAliasesRenamingSpec.
Import ListNotations.

(* ======================================================================== *)
(* The action                                                               *)
(* ======================================================================== *)

(* The aliases of one canonical element: the symbol of each name is
   moved, and each name keeps its name mode. Both maps of the
   structure that list aliases hold such a map. *)
Definition relabel_aliases_of_canonical_element (r : static_renaming)
    (aliases : Aliases.Aliases_of_canonical_element.t)
    : Aliases.Aliases_of_canonical_element.t :=
  Keyed.map_bindings (relabel_name r) (fun name_mode => name_mode) aliases.

(* The structure: each symbol in its three maps. In the map of
   canonical elements, the name and the simple of each binding; in the
   map from canonical names to their aliases, the name and each alias;
   in the map from constants to their aliases, each alias. A constant
   is not moved. A binding that another shadows is moved too. *)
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

(* The binding times and name modes of the typing environment: the
   keys are moved, and each entry stays with its key. *)
Definition relabel_binding_times {A : Type} (r : static_renaming)
    (binding_times_and_modes
      : Keyed.finite_map name (A * Binding_time.With_name_mode.t))
    : Keyed.finite_map name (A * Binding_time.With_name_mode.t) :=
  Keyed.map_bindings (relabel_name r) (fun entry => entry)
    binding_times_and_modes.

(* The resolver: the answer for a name is the answer of the resolver
   given for that name moved back by the inverse renaming. So at a
   name relabelled it answers what the resolver given answers at the
   name. *)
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

(* [Aliases.get_canonical_ignoring_name_mode] of the structure
   relabelled, at a name relabelled, answers what it answers of the
   structure at the name, relabelled. *)
Definition relabel_canonical_statement : Prop :=
  ∀ (r : static_renaming) (t : Aliases.t) (n : name),
    Aliases.get_canonical_ignoring_name_mode (relabel_aliases r t)
      (relabel_name r n)
    = relabel_simple r (Aliases.get_canonical_ignoring_name_mode t n).

(* The values relabelled respect the structure relabelled exactly
   when the values respect the structure. [relabel_env] keeps each
   variable and relabels its value. *)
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

(* The test [Aliases.invariant] answers of the structure relabelled,
   with the map and the resolver relabelled, the boolean that it
   answers of the structure with the map and the resolver. *)
Definition relabel_invariant_statement : Prop :=
  ∀ (A : Type) (r : static_renaming)
    (binding_time_resolver : name -> Binding_time.With_name_mode.t)
    (binding_times_and_modes
      : Keyed.finite_map name (A * Binding_time.With_name_mode.t))
    (t : Aliases.t),
    Aliases.invariant (relabel_resolver r binding_time_resolver)
      (relabel_binding_times r binding_times_and_modes) (relabel_aliases r t)
    = Aliases.invariant binding_time_resolver binding_times_and_modes t.
