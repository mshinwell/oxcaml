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

(* Renaming the aliases of the typing environment, and their free variables.

   This file is to be reviewed: the renamings ([rename_aliases],
   [rename_binding_times], [rename_resolver], [rename_alias_set],
   [rename_add_result]), [aliases_free_variables], and the statements.
   The compiler has nothing to check them against: its [Aliases.t] has
   neither [apply_renaming] nor [free_names]. Everything that holds names
   is to have a renaming and free names, and its functions are to commute
   with renaming (FlambdaNominalSpec.v; the compiler's directory nominal/).

   A renaming permutes variables and leaves symbols and constants alone.
   It renames the keys and the values of the three maps of the structure
   [Aliases.t], and the keys of the typing environment's map of binding
   times and name modes. The resolver is renamed by applying the inverse
   renaming to its argument, so a renamed name keeps its binding time and
   name mode. The free variables are all the variables written in the
   structure. The names that it speaks of ([aliases_mention],
   FlambdaEnvAliasesSpec.v) are those at either end of an alias found by
   lookup. Every variable it mentions is free, but it need not mention every
   free variable.

   The statements say that the renaming composes as renamings do, renames
   the free variables and the names spoken of, commutes with the functions
   on the structure, and keeps respect ([aliases_respected]), the invariant
   ([aliases_well_formed]) and the answers of the compiler's two checks.
   The statements about the functions have no premise. Where two aliases
   are equally early, the model takes the first of a list, which renaming
   keeps, and the compiler takes the first by an order on names, which
   renaming need not keep (FlambdaEnvAliasesSpec.v, "Differences").

   The last statement says that the structure, as an instance of the
   interface for things that contain names (FlambdaNameAbstractionSpec.v,
   after the compiler's [Contains_names.S]), has the laws of the interface. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaContainerTypesSpec
  FlambdaSemanticsSpec FlambdaNominalSpec FlambdaAlphaSpec
  FlambdaNameAbstractionSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaTypeRenameSpec FlambdaBindingTime
  FlambdaEnvAliases FlambdaEnvAliasesSpec.
Import ListNotations.

(* ======================================================================== *)
(* The renamings                                                            *)
(* ======================================================================== *)

Definition rename_aliases_of_canonical_element (r : renaming)
    (aliases : Aliases.Aliases_of_canonical_element.t)
    : Aliases.Aliases_of_canonical_element.t :=
  Keyed.map_bindings (rename_name r) (fun name_mode => name_mode) aliases.

(* The structure with every name in its three maps renamed. *)
Definition rename_aliases (r : renaming) (t : Aliases.t) : Aliases.t :=
  Aliases.make
    (Keyed.map_bindings (rename_name r) (rename_simple r)
       (Aliases.canonical_elements t))
    (Keyed.map_bindings (rename_name r) (rename_aliases_of_canonical_element r)
       (Aliases.aliases_of_canonical_names t))
    (Keyed.map_values (rename_aliases_of_canonical_element r)
       (Aliases.aliases_of_consts t)).

(* The map of binding times and name modes of the typing environment, with
   its keys renamed. *)
Definition rename_binding_times {A : Type} (r : renaming)
    (binding_times_and_modes
      : Keyed.finite_map name (A * Binding_time.With_name_mode.t))
    : Keyed.finite_map name (A * Binding_time.With_name_mode.t) :=
  Keyed.map_bindings (rename_name r) (fun entry => entry)
    binding_times_and_modes.

Definition rename_resolver (r : renaming)
    (binding_time_resolver : name -> Binding_time.With_name_mode.t)
    : name -> Binding_time.With_name_mode.t :=
  fun n => binding_time_resolver (rename_name (inverse_renaming r) n).

(* The result of [Aliases.add], renamed. *)
Definition rename_add_result (r : renaming) (result : Aliases.add_result)
    : Aliases.add_result :=
  Aliases.make_add_result
    (rename_aliases r (Aliases.add_result_t result))
    (rename_name r (Aliases.demoted_name result))
    (rename_simple r (Aliases.canonical_element result)).

(* A set of aliases, renamed. *)
Definition rename_alias_set (r : renaming) (set : Aliases.Alias_set.t)
    : Aliases.Alias_set.t :=
  Aliases.Alias_set.make (Aliases.Alias_set.set_const set)
    (map (rename_name r) (Aliases.Alias_set.set_names set)).

(* ======================================================================== *)
(* Free variables                                                           *)
(* ======================================================================== *)

Definition free_variables_of_aliases_of_canonical_element
    (aliases : Aliases.Aliases_of_canonical_element.t) : list variable :=
  flat_map (fun binding => free_variables_of_name (fst binding)) aliases.

(* The variables written in the structure. As for a type
   (FlambdaTypeGrammar.v, [free_variables]), a variable may be listed more
   than once, and the list includes the variables of a shadowed binding. *)
Definition aliases_free_variables (t : Aliases.t) : list variable :=
  flat_map
    (fun binding =>
       free_variables_of_name (fst binding)
       ++ free_variables_of_simple (snd binding))
    (Aliases.canonical_elements t)
  ++ flat_map
       (fun binding =>
          free_variables_of_name (fst binding)
          ++ free_variables_of_aliases_of_canonical_element (snd binding))
       (Aliases.aliases_of_canonical_names t)
  ++ flat_map
       (fun binding =>
          free_variables_of_aliases_of_canonical_element (snd binding))
       (Aliases.aliases_of_consts t).

(* ======================================================================== *)
(* The renamings of a structure act as the renamings do                     *)
(* ======================================================================== *)

Definition rename_aliases_identity_statement : Prop :=
  ∀ t : Aliases.t, rename_aliases identity_renaming t = t.

Definition rename_aliases_compose_statement : Prop :=
  ∀ (second first : renaming) (t : Aliases.t),
    rename_aliases (compose_renaming second first) t
    = rename_aliases second (rename_aliases first t).

Definition rename_aliases_extensional_statement : Prop :=
  ∀ (r r' : renaming) (t : Aliases.t),
    (∀ x : variable, rename_variable r x = rename_variable r' x) ->
    rename_aliases r t = rename_aliases r' t.

(* The free variables of the renamed structure are the renamed free
   variables. *)
Definition rename_free_variables_statement : Prop :=
  ∀ (r : renaming) (t : Aliases.t),
    aliases_free_variables (rename_aliases r t)
    = map (rename_variable r) (aliases_free_variables t).

(* A renaming that fixes the free variables of a structure leaves it as
   it is. *)
Definition rename_aliases_fixes_statement : Prop :=
  ∀ (r : renaming) (t : Aliases.t),
    (∀ x : variable,
      among x (aliases_free_variables t) = true -> rename_variable r x = x) ->
    rename_aliases r t = t.

(* The variables that the structure speaks of are among its free
   variables. In [Aliases.make [] [(Name_var x, [])] []], whose only binding
   gives [x] no alias, [x] is free but no name is spoken of. *)
Definition mentioned_free_statement : Prop :=
  ∀ (t : Aliases.t) (x : variable),
    aliases_mention t (Name_var x) ->
    among x (aliases_free_variables t) = true.

(* The names that the renamed structure speaks of are the renamed
   names. *)
Definition rename_mentioned_statement : Prop :=
  ∀ (r : renaming) (t : Aliases.t) (n : name),
    aliases_mention (rename_aliases r t) (rename_name r n)
    <-> aliases_mention t n.

(* ======================================================================== *)
(* The functions commute with renaming                                      *)
(* ======================================================================== *)

(* The equality test of simples. *)
Definition rename_simple_equal_statement : Prop :=
  ∀ (r : renaming) (s s' : simple),
    simple_equal (rename_simple r s) (rename_simple r s') = simple_equal s s'.

(* The order. *)
Definition rename_defined_earlier_statement : Prop :=
  ∀ (A : Type) (r : renaming)
    (binding_time_resolver : name -> Binding_time.With_name_mode.t)
    (binding_times_and_modes
      : Keyed.finite_map name (A * Binding_time.With_name_mode.t))
    (e e' : simple),
    Aliases.defined_earlier (rename_resolver r binding_time_resolver)
      (rename_binding_times r binding_times_and_modes) (rename_simple r e)
      (rename_simple r e')
    = Aliases.defined_earlier binding_time_resolver binding_times_and_modes
        e e'.

(* The canonical element. *)
Definition rename_canonical_statement : Prop :=
  ∀ (r : renaming) (t : Aliases.t) (n : name),
    Aliases.get_canonical_ignoring_name_mode (rename_aliases r t)
      (rename_name r n)
    = rename_simple r (Aliases.get_canonical_ignoring_name_mode t n).

(* The aliases of an element. *)
Definition rename_get_aliases_statement : Prop :=
  ∀ (r : renaming) (t : Aliases.t) (element : simple),
    Aliases.get_aliases (rename_aliases r t) (rename_simple r element)
    = rename_alias_set r (Aliases.get_aliases t element).

(* The canonical element at a name mode. *)
Definition rename_canonical_at_mode_statement : Prop :=
  ∀ (A : Type) (r : renaming)
    (binding_time_resolver : name -> Binding_time.With_name_mode.t)
    (binding_times_and_modes
      : Keyed.finite_map name (A * Binding_time.With_name_mode.t))
    (t : Aliases.t) (element : simple)
    (elt_name_mode min_name_mode : Name_mode.t)
    (min_binding_time : Binding_time.t),
    Aliases.get_canonical_element_exn (rename_resolver r binding_time_resolver)
      (rename_binding_times r binding_times_and_modes) (rename_aliases r t)
      (rename_simple r element) elt_name_mode min_name_mode min_binding_time
    = option_map (rename_simple r)
        (Aliases.get_canonical_element_exn binding_time_resolver
           binding_times_and_modes t element elt_name_mode min_name_mode
           min_binding_time).

(* Adding an alias. *)
Definition rename_add_statement : Prop :=
  ∀ (A : Type) (r : renaming)
    (binding_time_resolver : name -> Binding_time.With_name_mode.t)
    (binding_times_and_modes
      : Keyed.finite_map name (A * Binding_time.With_name_mode.t))
    (t : Aliases.t) (canonical_element1 canonical_element2 : simple),
    Aliases.add (rename_resolver r binding_time_resolver)
      (rename_binding_times r binding_times_and_modes) (rename_aliases r t)
      (rename_simple r canonical_element1)
      (rename_simple r canonical_element2)
    = match
        Aliases.add binding_time_resolver binding_times_and_modes t
          canonical_element1 canonical_element2
      with
      | None => None
      | Some Or_bottom.Bottom => Some Or_bottom.Bottom
      | Some (Or_bottom.Ok result) =>
        Some (Or_bottom.Ok (rename_add_result r result))
      end.

(* The renamed environment respects the renamed structure exactly when the
   environment respects the structure. *)
Definition rename_respected_statement : Prop :=
  ∀ (r : renaming) (t : Aliases.t) (vars : env),
    aliases_respected (rename_aliases r t) (rename_env r vars)
    <-> aliases_respected t vars.

(* The renamed structure has the invariant for the renamed typing
   environment exactly when the structure has it. *)
Definition rename_well_formed_statement : Prop :=
  ∀ (A : Type) (r : renaming)
    (binding_time_resolver : name -> Binding_time.With_name_mode.t)
    (binding_times_and_modes
      : Keyed.finite_map name (A * Binding_time.With_name_mode.t))
    (t : Aliases.t),
    aliases_well_formed (rename_resolver r binding_time_resolver)
      (rename_binding_times r binding_times_and_modes) (rename_aliases r t)
    <-> aliases_well_formed binding_time_resolver binding_times_and_modes t.

(* The compiler makes its two checks when its invariant checks are on.
   [Aliases.invariant] gives the same answer after renaming the structure
   and the typing environment as before, and [Aliases.invariant_add_result]
   after renaming a result of [Aliases.add] and the typing environment. *)
Definition rename_invariant_statement : Prop :=
  ∀ (A : Type) (r : renaming)
    (binding_time_resolver : name -> Binding_time.With_name_mode.t)
    (binding_times_and_modes
      : Keyed.finite_map name (A * Binding_time.With_name_mode.t))
    (t : Aliases.t),
    Aliases.invariant (rename_resolver r binding_time_resolver)
      (rename_binding_times r binding_times_and_modes) (rename_aliases r t)
    = Aliases.invariant binding_time_resolver binding_times_and_modes t.

Definition rename_invariant_add_result_statement : Prop :=
  ∀ (A : Type) (r : renaming)
    (binding_time_resolver : name -> Binding_time.With_name_mode.t)
    (binding_times_and_modes
      : Keyed.finite_map name (A * Binding_time.With_name_mode.t))
    (result : Aliases.add_result),
    Aliases.invariant_add_result (rename_resolver r binding_time_resolver)
      (rename_binding_times r binding_times_and_modes)
      (rename_add_result r result)
    = Aliases.invariant_add_result binding_time_resolver
        binding_times_and_modes result.

(* ======================================================================== *)
(* The structure as a thing that contains names                             *)
(* ======================================================================== *)

(* [Contains_names.S] for the aliases, with variables as the names: a
   permutation of variables acts by [rename_aliases], the free names are
   the free variables, and equality is [=]. *)
Definition aliases_contains_names : Nominal.contains_names Aliases.t :=
  Nominal.Contains_names (fun p t => rename_aliases (Renaming p []) t)
    aliases_free_variables eq.

(* It has the laws of the interface. *)
Definition aliases_nominal_statement : Prop :=
  Nominal.nominal aliases_contains_names.
