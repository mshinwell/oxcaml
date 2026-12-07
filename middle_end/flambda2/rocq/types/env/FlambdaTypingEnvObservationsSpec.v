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



(* This file defines when typing environments have the same observations.
   It states that this relation is an equivalence.

   [same_observations_on P t1 t2] is a conjunction of eighteen comparisons
   of [t1] and [t2]. The first five are made at every name that has the
   property [P]: (1) [Typing_env.find] with no kind expected, (2) the
   canonical element ignoring the name mode, (3) the name mode and (4) the
   binding time that [Typing_env.binding_time_and_mode] answers, and (5)
   the aliases of the canonical element. The other thirteen do not depend
   on [P]: (6) the map from names to canonical elements, the aliases of (7)
   canonical names and (8) constants, (9) the earlier levels, (10) to (13)
   the equations, defined variables, binding times and scope of the current
   level, (14) the defined symbols, (15) the code age relation, (16) the
   bottom flag, and (17) the next and (18) the least binding time.
   Other files write "[t1] and [t2] have the same observations at [P]" for
   the whole conjunction. [same_observations] is the case where every name
   has [P].

   Comparisons 5 to 8 and 10 to 12 compare two maps by what their lookups
   answer at every key, so only the first binding of each key matters.
   Comparison 14 compares two lists up to order; 9 and 15 compare a field as
   it is. Two environments that have the same observations need not be
   equal.

   The proofs are in FlambdaTypingEnvObservationsProofs.v. *)

From Stdlib Require Import ZArith List Bool Permutation.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaContainerTypesSpec.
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

(* At every key, the lookup with [eqb] answers a set of aliases in both
   maps or in neither, and the two sets found at a key have the same
   lookups. *)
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

(* This is the set of aliases, each with its name mode, that [tenv] holds
   for the canonical element of [n] found ignoring the name mode. It is
   empty if [tenv] holds none. *)
Definition aliases_of_canonical_element_of (tenv : Typing_env.t) (n : name)
    : Aliases.Aliases_of_canonical_element.t :=
  Aliases.get_aliases_of_canonical_element (Typing_env.aliases tenv)
    (Typing_env.get_canonical_simple_ignoring_name_mode tenv
       (simple_of_name n)).

(* These are the eighteen comparisons, in the order of the head comment.
   The first five are at the names that have [P]. *)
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

(* This is [same_observations_on] at the property that every name has,
   so the first five comparisons are made at every name. *)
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

(* The same observations at [Q] give the same observations at any [P]
   contained in [Q]: only the first five comparisons depend on the
   property. *)
Definition same_observations_on_fewer_names_statement : Prop :=
  ∀ (P Q : name -> Prop) (t1 t2 : Typing_env.t),
    (∀ n : name, P n -> Q n) ->
    same_observations_on Q t1 t2 -> same_observations_on P t1 t2.
