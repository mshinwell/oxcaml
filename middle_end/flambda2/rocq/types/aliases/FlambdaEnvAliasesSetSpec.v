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

(* Sets of aliases, and making a name the alias of every element of a set.

   This file is to be reviewed, with the functions of [Aliases.Alias_set]
   and [Aliases.add_alias_set] in FlambdaEnvAliases.v, against
   [Alias_set] and [add_alias_set] in
   middle_end/flambda2/types/env/aliases.ml. The functions are checked
   against the OCaml; this file states what they answer.

   A set of aliases ([Aliases.Alias_set.t]) holds the aliases of one
   simple: at most one constant, and names. The binary join and two
   rewrites of the simplifier intersect and filter such sets, then choose
   one element of the result ([find_best], [get_singleton]) or make a name
   the alias of its elements ([Aliases.add_alias_set]).

   The statements say what each function on sets answers. Of
   [Aliases.add_alias_set] they say how it changes the classes, which
   conditions on the structure it keeps, and when it has no fatal error.
   These functions, and the calls of the replay of
   FlambdaEnvAliasesReplay.v, commute with renaming, with no premise.

   Differences from the OCaml, all deliberate:
   - The names of a set are a list where the OCaml has a map from names
     to coercions; there are no coercions. A name may be in the list
     twice; nothing depends on it.
   - Where the OCaml takes names in the order on names, the model takes
     them in the order of the list (discrepancy T3-7). The order can change
     which name is chosen and how the merged classes are stored. Renaming
     keeps the order of the list.
   - The fatal error of the OCaml's [add_alias_set] on two different
     constants is [None].

   The proofs are in FlambdaEnvAliasesSetProofs.v, which needs no
   review. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaContainerTypesSpec
  FlambdaSemanticsSpec FlambdaNominalSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaTypeRenameSpec FlambdaBindingTime
  FlambdaEnvAliases FlambdaEnvAliasesSpec FlambdaEnvAliasesRenamingSpec
  FlambdaEnvAliasesReplay.
Import ListNotations.

Local Open Scope Z_scope.

(* ======================================================================== *)
(* The functions on sets                                                    *)
(* ======================================================================== *)

Definition singleton_has_statement : Prop :=
  ∀ e e' : simple,
    alias_set_has (Aliases.Alias_set.singleton e) e' <-> e' = e.

Definition empty_has_statement : Prop :=
  ∀ e : simple, ~ alias_set_has Aliases.Alias_set.empty e.

Definition is_empty_has_statement : Prop :=
  ∀ set : Aliases.Alias_set.t,
    Aliases.Alias_set.is_empty set = true
    <-> (∀ e : simple, ~ alias_set_has set e).

Definition inter_has_statement : Prop :=
  ∀ (set set' : Aliases.Alias_set.t) (e : simple),
    alias_set_has (Aliases.Alias_set.inter set set') e
    <-> alias_set_has set e ∧ alias_set_has set' e.

Definition filter_has_statement : Prop :=
  ∀ (set : Aliases.Alias_set.t) (f : simple -> bool) (e : simple),
    alias_set_has (Aliases.Alias_set.filter set f) e
    <-> alias_set_has set e ∧ f e = true.

(* ======================================================================== *)
(* Choosing an element                                                      *)
(* ======================================================================== *)

(* The rank of an alias: a constant is better than a symbol, which is
   better than a variable. The lower rank is the better. *)
Definition alias_rank (e : simple) : Z :=
  match e with
  | Const _ => 0
  | Symbol _ => 1
  | Var _ => 2
  end.

Definition find_best_has_statement : Prop :=
  ∀ (set : Aliases.Alias_set.t) (e : simple),
    Aliases.Alias_set.find_best set = Some e -> alias_set_has set e.

Definition find_best_best_statement : Prop :=
  ∀ (set : Aliases.Alias_set.t) (e e' : simple),
    Aliases.Alias_set.find_best set = Some e ->
    alias_set_has set e' ->
    alias_rank e <= alias_rank e'.

Definition find_best_none_statement : Prop :=
  ∀ set : Aliases.Alias_set.t,
    Aliases.Alias_set.find_best set = None
    <-> Aliases.Alias_set.is_empty set = true.

(* [get_singleton] answers the element of a set that has exactly one. *)
Definition get_singleton_statement : Prop :=
  ∀ (set : Aliases.Alias_set.t) (e : simple),
    Aliases.Alias_set.get_singleton set = Some e
    <-> (∀ e' : simple, alias_set_has set e' <-> e' = e).

Definition choose_opt_has_statement : Prop :=
  ∀ (set : Aliases.Alias_set.t) (e : simple),
    Aliases.Alias_set.choose_opt set = Some e -> alias_set_has set e.

(* [choose_opt] has no answer for the empty set, and none for a set that
   has a constant and a name, though that set is not empty. The OCaml is
   the same (discrepancy T3-4). *)
Definition choose_opt_none_statement : Prop :=
  ∀ set : Aliases.Alias_set.t,
    Aliases.Alias_set.choose_opt set = None
    <-> Aliases.Alias_set.is_empty set = true
        ∨ (∃ (c : const) (n : name),
            alias_set_has set (Const c)
            ∧ alias_set_has set (simple_of_name n)).

(* ======================================================================== *)
(* Adding a set of aliases                                                  *)
(* ======================================================================== *)

(* A simple that [Aliases.add_alias_set t name aliases] puts in the
   class of [name]: one in the class of [name] in [t], or in the class of
   an element of the set. *)
Definition merged_by_set (t : Aliases.t) (name : name)
    (aliases : Aliases.Alias_set.t) (e : simple) : Prop :=
  aliased t e (simple_of_name name)
  ∨ (∃ e' : simple, alias_set_has aliases e' ∧ aliased t e e').

(* If [t] is consistent and the call answers [t'], two simples are in one
   class of [t'] exactly when they are in one class of [t] or both are
   [merged_by_set]. *)
Definition add_alias_set_aliased_statement : Prop :=
  ∀ (A : Type) (binding_time_resolver : name -> Binding_time.With_name_mode.t)
    (binding_times_and_modes
      : Keyed.finite_map name (A * Binding_time.With_name_mode.t))
    (t : Aliases.t) (name : name) (aliases : Aliases.Alias_set.t)
    (t' : Aliases.t) (e e' : simple),
    aliases_consistent t ->
    Aliases.add_alias_set binding_time_resolver binding_times_and_modes t
      name aliases
    = Some t' ->
    (aliased t' e e'
     <-> aliased t e e'
         ∨ (merged_by_set t name aliases e ∧ merged_by_set t name aliases e')).

(* A valuation that respects the aliases and gives every element of the
   set the value of [name] respects them afterwards. *)
Definition add_alias_set_respected_statement : Prop :=
  ∀ (A : Type) (binding_time_resolver : name -> Binding_time.With_name_mode.t)
    (binding_times_and_modes
      : Keyed.finite_map name (A * Binding_time.With_name_mode.t))
    (t : Aliases.t) (name : name) (aliases : Aliases.Alias_set.t)
    (t' : Aliases.t) (vars : env),
    Aliases.add_alias_set binding_time_resolver binding_times_and_modes t
      name aliases
    = Some t' ->
    aliases_respected t vars ->
    (∀ e : simple,
      alias_set_has aliases e ->
      eval_simple vars e = value_of_name vars name) ->
    aliases_respected t' vars.

Definition add_alias_set_consistent_statement : Prop :=
  ∀ (A : Type) (binding_time_resolver : name -> Binding_time.With_name_mode.t)
    (binding_times_and_modes
      : Keyed.finite_map name (A * Binding_time.With_name_mode.t))
    (t : Aliases.t) (name : name) (aliases : Aliases.Alias_set.t)
    (t' : Aliases.t),
    aliases_consistent t ->
    Aliases.add_alias_set binding_time_resolver binding_times_and_modes t
      name aliases
    = Some t' ->
    aliases_consistent t'.

Definition add_alias_set_name_modes_recorded_statement : Prop :=
  ∀ (A : Type) (binding_time_resolver : name -> Binding_time.With_name_mode.t)
    (binding_times_and_modes
      : Keyed.finite_map name (A * Binding_time.With_name_mode.t))
    (t : Aliases.t) (name : name) (aliases : Aliases.Alias_set.t)
    (t' : Aliases.t),
    name_modes_recorded binding_times_and_modes t ->
    Aliases.add_alias_set binding_time_resolver binding_times_and_modes t
      name aliases
    = Some t' ->
    name_modes_recorded binding_times_and_modes t'.

(* In a consistent structure whose canonical elements are earliest, they
   stay earliest if every two different canonical elements that the call
   puts in one class are [comparable]: one is earlier than the other. *)
Definition add_alias_set_earliest_statement : Prop :=
  ∀ (A : Type) (binding_time_resolver : name -> Binding_time.With_name_mode.t)
    (binding_times_and_modes
      : Keyed.finite_map name (A * Binding_time.With_name_mode.t))
    (t : Aliases.t) (name : name) (aliases : Aliases.Alias_set.t)
    (t' : Aliases.t),
    aliases_consistent t ->
    canonical_elements_earliest binding_time_resolver
      binding_times_and_modes t ->
    (* CR-someday mshinwell: This premise leaves out calls that put in one
       class two canonical elements neither of which is earlier than the
       other: two symbols, or two variables that neither the binding times
       nor the resolver order. There the canonical element afterwards may
       depend on the order of the names of the set. *)
    (∀ e e' : simple,
      is_canonical t e ->
      is_canonical t e' ->
      merged_by_set t name aliases e ->
      merged_by_set t name aliases e' ->
      e <> e' ->
      comparable binding_time_resolver binding_times_and_modes e e') ->
    Aliases.add_alias_set binding_time_resolver binding_times_and_modes t
      name aliases
    = Some t' ->
    canonical_elements_earliest binding_time_resolver
      binding_times_and_modes t'.

(* There is no fatal error when the structure is consistent and some
   valuation respects it and gives every element of the set the value of
   [name]. Like [add_defined_statement], this is about the model. *)
Definition add_alias_set_defined_statement : Prop :=
  ∀ (A : Type) (binding_time_resolver : name -> Binding_time.With_name_mode.t)
    (binding_times_and_modes
      : Keyed.finite_map name (A * Binding_time.With_name_mode.t))
    (t : Aliases.t) (name : name) (aliases : Aliases.Alias_set.t)
    (vars : env),
    aliases_consistent t ->
    aliases_respected t vars ->
    (∀ e : simple,
      alias_set_has aliases e ->
      eval_simple vars e = value_of_name vars name) ->
    Aliases.add_alias_set binding_time_resolver binding_times_and_modes t
      name aliases
    <> None.

(* Afterwards the structure mentions only names that it mentioned before,
   [name] and the names of the set. *)
Definition add_alias_set_mentioned_statement : Prop :=
  ∀ (A : Type) (binding_time_resolver : name -> Binding_time.With_name_mode.t)
    (binding_times_and_modes
      : Keyed.finite_map name (A * Binding_time.With_name_mode.t))
    (t : Aliases.t) (name : name) (aliases : Aliases.Alias_set.t)
    (t' : Aliases.t) (n : FlambdaTypeGrammar.name),
    Aliases.add_alias_set binding_time_resolver binding_times_and_modes t
      name aliases
    = Some t' ->
    aliases_mention t' n ->
    aliases_mention t n ∨ n = name ∨ alias_set_has aliases (simple_of_name n).

(* ======================================================================== *)
(* Renaming                                                                 *)
(* ======================================================================== *)

(* The functions on sets and [Aliases.add_alias_set] commute with
   renaming, with no premise: where a function chooses among names it takes
   the first of a list, and renaming keeps the order of the list. *)

Definition rename_alias_set_has_statement : Prop :=
  ∀ (r : renaming) (set : Aliases.Alias_set.t) (e : simple),
    alias_set_has (rename_alias_set r set) (rename_simple r e)
    <-> alias_set_has set e.

Definition rename_singleton_statement : Prop :=
  ∀ (r : renaming) (e : simple),
    Aliases.Alias_set.singleton (rename_simple r e)
    = rename_alias_set r (Aliases.Alias_set.singleton e).

Definition rename_is_empty_statement : Prop :=
  ∀ (r : renaming) (set : Aliases.Alias_set.t),
    Aliases.Alias_set.is_empty (rename_alias_set r set)
    = Aliases.Alias_set.is_empty set.

Definition rename_inter_statement : Prop :=
  ∀ (r : renaming) (set set' : Aliases.Alias_set.t),
    Aliases.Alias_set.inter (rename_alias_set r set)
      (rename_alias_set r set')
    = rename_alias_set r (Aliases.Alias_set.inter set set').

(* [filter] of the renamed set by [f] is the renamed [filter] of the set
   by the test that applies [f] to the renamed simple. *)
Definition rename_filter_statement : Prop :=
  ∀ (r : renaming) (set : Aliases.Alias_set.t) (f : simple -> bool),
    Aliases.Alias_set.filter (rename_alias_set r set) f
    = rename_alias_set r
        (Aliases.Alias_set.filter set (fun e => f (rename_simple r e))).

Definition rename_find_best_statement : Prop :=
  ∀ (r : renaming) (set : Aliases.Alias_set.t),
    Aliases.Alias_set.find_best (rename_alias_set r set)
    = option_map (rename_simple r) (Aliases.Alias_set.find_best set).

Definition rename_get_singleton_statement : Prop :=
  ∀ (r : renaming) (set : Aliases.Alias_set.t),
    Aliases.Alias_set.get_singleton (rename_alias_set r set)
    = option_map (rename_simple r) (Aliases.Alias_set.get_singleton set).

Definition rename_choose_opt_statement : Prop :=
  ∀ (r : renaming) (set : Aliases.Alias_set.t),
    Aliases.Alias_set.choose_opt (rename_alias_set r set)
    = option_map (rename_simple r) (Aliases.Alias_set.choose_opt set).

Definition rename_add_alias_set_statement : Prop :=
  ∀ (A : Type) (r : renaming)
    (binding_time_resolver : name -> Binding_time.With_name_mode.t)
    (binding_times_and_modes
      : Keyed.finite_map name (A * Binding_time.With_name_mode.t))
    (t : Aliases.t) (name : name) (aliases : Aliases.Alias_set.t),
    Aliases.add_alias_set (rename_resolver r binding_time_resolver)
      (rename_binding_times r binding_times_and_modes) (rename_aliases r t)
      (rename_name r name) (rename_alias_set r aliases)
    = option_map (rename_aliases r)
        (Aliases.add_alias_set binding_time_resolver binding_times_and_modes
           t name aliases).

(* ======================================================================== *)
(* The calls replayed                                                       *)
(* ======================================================================== *)

(* [rename_call r c] renames every name among the arguments of [c], a call
   of the replay (FlambdaEnvAliasesReplay.v). Name modes and binding times
   hold no names. *)
Definition rename_call (r : renaming) (c : Aliases_replay.call)
    : Aliases_replay.call :=
  match c with
  | Aliases_replay.Add canonical_element1 canonical_element2 =>
    Aliases_replay.Add (rename_simple r canonical_element1)
      (rename_simple r canonical_element2)
  | Aliases_replay.Add_alias_set name aliases =>
    Aliases_replay.Add_alias_set (rename_name r name)
      (rename_alias_set r aliases)
  | Aliases_replay.Get_canonical_ignoring_name_mode name =>
    Aliases_replay.Get_canonical_ignoring_name_mode (rename_name r name)
  | Aliases_replay.Get_canonical_element_exn element elt_name_mode
      min_name_mode min_binding_time =>
    Aliases_replay.Get_canonical_element_exn (rename_simple r element)
      elt_name_mode min_name_mode min_binding_time
  | Aliases_replay.Get_aliases element =>
    Aliases_replay.Get_aliases (rename_simple r element)
  | Aliases_replay.Invariant => Aliases_replay.Invariant
  end.

(* [rename_answer r a] renames every name in [a], an answer of the replay.
   The booleans that the compiler's checks answer stay as they are. *)
Definition rename_answer (r : renaming) (a : Aliases_replay.answer)
    : Aliases_replay.answer :=
  match a with
  | Aliases_replay.Added demoted_name canonical_element
      invariant_add_result =>
    Aliases_replay.Added (rename_name r demoted_name)
      (rename_simple r canonical_element) invariant_add_result
  | Aliases_replay.Added_bottom => Aliases_replay.Added_bottom
  | Aliases_replay.Added_set => Aliases_replay.Added_set
  | Aliases_replay.Fatal_error => Aliases_replay.Fatal_error
  | Aliases_replay.Canonical_element element =>
    Aliases_replay.Canonical_element (rename_simple r element)
  | Aliases_replay.Not_found => Aliases_replay.Not_found
  | Aliases_replay.Aliases_of aliases =>
    Aliases_replay.Aliases_of (rename_alias_set r aliases)
  | Aliases_replay.Invariant_holds holds =>
    Aliases_replay.Invariant_holds holds
  end.

(* One call: the renamed call on the renamed structure, with the resolver
   and the map of binding times renamed, gives the renamed structure and
   the renamed answer. *)
Definition rename_replay_one_statement : Prop :=
  ∀ (A : Type) (r : renaming)
    (binding_time_resolver : name -> Binding_time.With_name_mode.t)
    (binding_times_and_modes
      : Keyed.finite_map name (A * Binding_time.With_name_mode.t))
    (t : Aliases.t) (c : Aliases_replay.call),
    Aliases_replay.one (rename_resolver r binding_time_resolver)
      (rename_binding_times r binding_times_and_modes) (rename_aliases r t)
      (rename_call r c)
    = (rename_aliases r
         (fst
            (Aliases_replay.one binding_time_resolver binding_times_and_modes
               t c)),
       rename_answer r
         (snd
            (Aliases_replay.one binding_time_resolver binding_times_and_modes
               t c))).

(* The same holds of a list of calls, made in order from a structure. *)
Definition rename_replay_from_statement : Prop :=
  ∀ (A : Type) (r : renaming)
    (binding_time_resolver : name -> Binding_time.With_name_mode.t)
    (binding_times_and_modes
      : Keyed.finite_map name (A * Binding_time.With_name_mode.t))
    (t : Aliases.t) (calls : list Aliases_replay.call),
    Aliases_replay.run_from (rename_resolver r binding_time_resolver)
      (rename_binding_times r binding_times_and_modes) (rename_aliases r t)
      (map (rename_call r) calls)
    = (rename_aliases r
         (fst
            (Aliases_replay.run_from binding_time_resolver
               binding_times_and_modes t calls)),
       map (rename_answer r)
         (snd
            (Aliases_replay.run_from binding_time_resolver
               binding_times_and_modes t calls))).

(* The same from the empty structure: the answers of the renamed calls
   are the renamed answers. *)
(* CR-someday mshinwell: [rename_replay_statement] does not cover a
   compiler call that chooses among names by their order: renaming need not
   preserve that order. *)
Definition rename_replay_statement : Prop :=
  ∀ (A : Type) (r : renaming)
    (binding_time_resolver : name -> Binding_time.With_name_mode.t)
    (binding_times_and_modes
      : Keyed.finite_map name (A * Binding_time.With_name_mode.t))
    (calls : list Aliases_replay.call),
    Aliases_replay.run (rename_resolver r binding_time_resolver)
      (rename_binding_times r binding_times_and_modes)
      (map (rename_call r) calls)
    = map (rename_answer r)
        (Aliases_replay.run binding_time_resolver binding_times_and_modes
           calls).
