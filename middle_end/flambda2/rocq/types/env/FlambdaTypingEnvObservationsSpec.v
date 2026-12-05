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



(* This file defines when two typing environments have the same
   observations, and states that this is an equivalence.

   [same_observations_on P t1 t2] is a conjunction of eighteen
   comparisons of [t1] and [t2], listed here in the order of the
   conjunction. The first five are made at every name [n] that has
   the property [P]. The other thirteen do not depend on [P]. In the
   files that use this definition, "[t1] and [t2] have the same
   observations at [P]" means the whole of
   [same_observations_on P t1 t2], and not its first five comparisons
   alone.

   1. [Typing_env.find], with no kind expected, answers the same for
      [n]: the same type, or [None] for both.
   2. The canonical element of [n], with the name mode ignored, is
      the same.
   3. [Typing_env.binding_time_and_mode] answers for [n] the same
      name mode, or [None] for both.
   4. It answers for [n] the same binding time, or [None] for both.
   5. The aliases of the canonical element of [n] answer the same at
      every name: the name is an alias in both, with the same name
      mode, or in neither. The name that is looked up need not have
      [P].
   6. The map from a name to its canonical element answers the same
      at every name: the same simple, or no entry in both.
   7. The map from a canonical name to its aliases has an entry at
      the same names, and at each of them the two sets of aliases
      answer the same at every name.
   8. The same, for the map from a constant to its aliases.
   9. The earlier levels are equal.
   10. The equations of the current level answer the same at every
       name: the same type, or none in both.
   11. The variables that the current level defines answer the same
       at every variable: the same kind, or none in both.
   12. The map of the current level from a binding time to its
       variables answers the same at every binding time: the same
       list of variables, or none in both.
   13. The scope of the current level is the same.
   14. The defined symbols are the same list up to the order: each
       symbol is in the two lists the same number of times.
   15. The code age relation is equal.
   16. The bottom flag is the same.
   17. The next binding time is the same.
   18. The least binding time is the same.

   [same_observations] is [same_observations_on] at the property
   that every name has. If every name that has [P] has [Q], two
   environments that have the same observations at [Q] have the same
   observations at [P].

   Two environments that are equal have the same observations. Two
   environments that have the same observations need not be equal:
   for example, the fourteenth comparison is of two lists up to the
   order.

   How a map is compared. A map of the model is a list of bindings,
   and its lookup answers the first binding of the key. Comparisons
   5, 6, 7, 8, 10, 11 and 12 compare two maps by what the lookup
   answers at every key. So they do not see the order in which the
   bindings of two keys stand, or a binding that lies under an
   earlier binding of the same key. What the lookup answers is
   compared as it is: a type as a type, and a list of variables as a
   list. In 7 and 8 the set of aliases that the lookup answers is
   itself compared by its lookup. Comparisons 9 and 15 compare a
   field as it is, with the order of each list in it.

   The levels and the binding times. Comparisons 9 to 13 are of the
   levels of the environment: the earlier levels as they are, and the
   scope and the contents of the current level. Comparisons 4, 12, 17
   and 18 are of binding times. So two environments in which
   [Typing_env.find] answers the same at every name can fail to have
   the same observations: for example, where their earlier levels
   differ, or where [Typing_env.binding_time_and_mode] answers two
   binding times for a name that has [P].

   What the first, the third and the fourth comparison see of the map
   from names to types.

   - The first is [Typing_env.find] with no kind expected. In an
     environment whose bottom flag is true, [Typing_env.find]
     answers, for a name that has an entry in the map, the bottom
     type of the kind of the type of the entry: the kind of the
     stored type is seen and the rest of it is not. For a defined
     symbol that has no entry it answers [any_non_null_value],
     whatever the bottom flag.
   - For a symbol, the third and the fourth are the normal name mode
     and the binding time of symbols, whatever the map holds. For a
     variable that has no entry, both are [None]. For a variable that
     has an entry, the fourth is the binding time of the entry. The
     third is [In_types] if that binding time is at least
     [Binding_time.earliest_var] and before the least binding time of
     the environment; otherwise it is the name mode of the entry.
   - A name that does not have [P] can still occur in a comparison
     that does not depend on [P], or in what a lookup answers at a
     name that has [P].

   The proofs are in FlambdaTypingEnvObservationsProofs.v. *)

From Stdlib Require Import ZArith List Bool Permutation.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaMapSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaBindingTime FlambdaCodeAgeRelation FlambdaEnvAliases
  FlambdaTypingEnv.
Import ListNotations.

(* ======================================================================== *)
(* Maps that answer the same                                                *)
(* ======================================================================== *)

(* At every key, the lookup with [eqb] answers the same in the two
   maps: the same value, or none in both. *)
Definition same_lookups {K A : Type} (eqb : K -> K -> bool)
    (m1 m2 : Keyed.finite_map K A) : Prop :=
  ∀ k : K, Keyed.lookup eqb k m1 = Keyed.lookup eqb k m2.

(* At every key, the lookup with [eqb] answers a set of aliases in
   both maps or in neither; where it answers one in both, the two
   sets answer the same name mode at every name, or none in both. *)
Definition same_alias_sets_by_key {K : Type} (eqb : K -> K -> bool)
    (m1 m2 : Keyed.finite_map K Aliases.Aliases_of_canonical_element.t)
    : Prop :=
  ∀ k : K,
    match Keyed.lookup eqb k m1, Keyed.lookup eqb k m2 with
    | Some aliases1, Some aliases2 => same_lookups name_eqb aliases1 aliases2
    | None, None => True
    | Some _, None | None, Some _ => False
    end.

(* ======================================================================== *)
(* The observations                                                         *)
(* ======================================================================== *)

(* The canonical element of the name is looked up with the name mode
   ignored. This is the set of aliases that the aliases of the
   environment hold for that canonical element, each alias with its
   name mode; it is the empty set where they hold none. *)
Definition aliases_of_canonical_element_of (tenv : Typing_env.t) (n : name)
    : Aliases.Aliases_of_canonical_element.t :=
  Aliases.get_aliases_of_canonical_element (Typing_env.aliases tenv)
    (Typing_env.get_canonical_simple_ignoring_name_mode tenv
       (simple_of_name n)).

(* The eighteen comparisons, in the order of the list at the head of
   the file. The first five are at the names that have [P]. *)
Definition same_observations_on (P : name -> Prop) (t1 t2 : Typing_env.t)
    : Prop :=
  let level1 := Typing_env.One_level.level (Typing_env.current_level t1) in
  let level2 := Typing_env.One_level.level (Typing_env.current_level t2) in
  (∀ n : name, P n -> Typing_env.find t1 n None = Typing_env.find t2 n None)
  ∧ (∀ n : name,
       P n ->
       Typing_env.get_canonical_simple_ignoring_name_mode t1
         (simple_of_name n)
       = Typing_env.get_canonical_simple_ignoring_name_mode t2
           (simple_of_name n))
  ∧ (∀ n : name,
       P n ->
       option_map Binding_time.With_name_mode.name_mode
         (Typing_env.binding_time_and_mode t1 n)
       = option_map Binding_time.With_name_mode.name_mode
           (Typing_env.binding_time_and_mode t2 n))
  ∧ (∀ n : name,
       P n ->
       option_map Binding_time.With_name_mode.binding_time
         (Typing_env.binding_time_and_mode t1 n)
       = option_map Binding_time.With_name_mode.binding_time
           (Typing_env.binding_time_and_mode t2 n))
  ∧ (∀ n : name,
       P n ->
       same_lookups name_eqb (aliases_of_canonical_element_of t1 n)
         (aliases_of_canonical_element_of t2 n))
  ∧ same_lookups name_eqb
      (Aliases.canonical_elements (Typing_env.aliases t1))
      (Aliases.canonical_elements (Typing_env.aliases t2))
  ∧ same_alias_sets_by_key name_eqb
      (Aliases.aliases_of_canonical_names (Typing_env.aliases t1))
      (Aliases.aliases_of_canonical_names (Typing_env.aliases t2))
  ∧ same_alias_sets_by_key const_eqb
      (Aliases.aliases_of_consts (Typing_env.aliases t1))
      (Aliases.aliases_of_consts (Typing_env.aliases t2))
  ∧ Typing_env.prev_levels t1 = Typing_env.prev_levels t2
  ∧ same_lookups name_eqb (Typing_env_level.equations level1)
      (Typing_env_level.equations level2)
  ∧ (∀ x : variable,
       lookup x (Typing_env_level.defined_vars level1)
       = lookup x (Typing_env_level.defined_vars level2))
  ∧ same_lookups Z.eqb (Typing_env_level.binding_times level1)
      (Typing_env_level.binding_times level2)
  ∧ Typing_env.One_level.scope (Typing_env.current_level t1)
    = Typing_env.One_level.scope (Typing_env.current_level t2)
  ∧ Permutation (Typing_env.defined_symbols t1)
      (Typing_env.defined_symbols t2)
  ∧ Typing_env.code_age_relation t1 = Typing_env.code_age_relation t2
  ∧ Typing_env.is_bottom t1 = Typing_env.is_bottom t2
  ∧ Typing_env.next_binding_time t1 = Typing_env.next_binding_time t2
  ∧ Typing_env.min_binding_time t1 = Typing_env.min_binding_time t2.

(* [same_observations_on] at the property that every name has: the
   first five comparisons are made at every name. *)
Definition same_observations (t1 t2 : Typing_env.t) : Prop :=
  same_observations_on (fun _ : name => True) t1 t2.

(* ======================================================================== *)
(* An equivalence                                                           *)
(* ======================================================================== *)

(* For each property [P] of names, [same_observations_on P] is
   reflexive, symmetric and transitive. *)
Definition same_observations_on_equivalence_statement : Prop :=
  ∀ P : name -> Prop,
    (∀ t : Typing_env.t, same_observations_on P t t)
    ∧ (∀ t1 t2 : Typing_env.t,
         same_observations_on P t1 t2 -> same_observations_on P t2 t1)
    ∧ ∀ t1 t2 t3 : Typing_env.t,
        same_observations_on P t1 t2 -> same_observations_on P t2 t3 ->
        same_observations_on P t1 t3.

(* Every name that has [P] has [Q], and [t1] and [t2] have the same
   observations at [Q]. Then they have the same observations at [P].
   Only the first five comparisons depend on the property. *)
Definition same_observations_on_fewer_names_statement : Prop :=
  ∀ (P Q : name -> Prop) (t1 t2 : Typing_env.t),
    (∀ n : name, P n -> Q n) ->
    same_observations_on Q t1 t2 -> same_observations_on P t1 t2.
