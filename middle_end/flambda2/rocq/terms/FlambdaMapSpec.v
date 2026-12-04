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

(* Finite maps and sets keyed by names: the one representation of
   environments, in the semantics and in the types alike. Variables,
   continuations, symbols, code ids and value slots are all [positive]
   (FlambdaModel.v), so one map and one set serve where the compiler has
   [Variable.Map], [Symbol.Map], [Code_id.Map], [Continuation.Map] and
   [Value_slot.Map], and the sets of each. In this order:
   - sets of names: a list, in which a name may occur more than once
     ([among]), with [all_among], [without], [inter], [distinct],
     [dedup] and [same_names];
   - maps: an association list ([finite_map]) in which the first binding
     of a name is the one that counts ([lookup]); to bind a name is to
     cons a pair. Then [is_bound], [unbind], [map_values], [domain],
     [tabulate], [compact], [filter_bindings], [merge], [union_with],
     [inter_with], [map_equal] and [map_included];
   - what each operation does, stated by [lookup] and [among];
   - [Keyed]: every definition on names again, for keys of any type,
     each that compares keys taking the test of equality of the keys as
     its first argument, for the maps of the types that are keyed by
     tags and by numbers; and what those do, each under the premises
     that the statement names. The definitions on names are those
     of [Keyed] at [Pos.eqb], by computation ([names_are_keys_statement]),
     so a lemma about [Keyed] applies to them as it stands.

   For a writer of the model: whatever maps names to things or collects
   names is built with what is here, and no file defines its own lookup,
   membership test or merge. Two maps that bind the same names to the
   same things need not be equal: say [map_equal], not [=]. Only [lookup]
   and consing look at the list. An operation added from now on is added
   to [Keyed] only.

   README.md of this folder, section "FlambdaMapSpec.v", says why lists,
   what was rejected, what it costs, why the test of keys is an argument,
   and the one exception, the typing environment of types/naive/. The
   lemmas are in FlambdaMapProofs.v. Next: semantics/FlambdaValueSpec.v,
   the values that the environments hold. *)

From Stdlib Require Import PArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
Import ListNotations.

(* ======================================================================== *)
(* Sets of names                                                            *)
(* ======================================================================== *)

(* [Set.mem]. *)
Definition among (name : positive) (names : list positive) : bool :=
  existsb (Pos.eqb name) names.

(* [Set.subset]. *)
Definition all_among (names allowed : list positive) : bool :=
  forallb (fun name => among name allowed) names.

(* [Set.diff names bound]. *)
Definition without (bound names : list positive) : list positive :=
  filter (fun name => negb (among name bound)) names.

(* [Set.inter]. *)
Definition inter (names names' : list positive) : list positive :=
  filter (fun name => among name names') names.

(* No name occurs twice. *)
Fixpoint distinct (names : list positive) : bool :=
  match names with
  | [] => true
  | name :: names => negb (among name names) && distinct names
  end.

(* The same names, each once: the first occurrence of each is kept. *)
Fixpoint dedup (names : list positive) : list positive :=
  match names with
  | [] => []
  | name :: names => name :: without [name] (dedup names)
  end.

(* Two lists are the same set. *)
Definition same_names (names names' : list positive) : Prop :=
  ∀ name : positive, among name names = among name names'.

(* ======================================================================== *)
(* Maps                                                                     *)
(* ======================================================================== *)

Definition finite_map (A : Type) : Type := list (positive * A).

(* [Map.find_opt]: the first binding of a name. *)
Fixpoint lookup {A : Type} (name : positive) (bindings : list (positive * A))
    : option A :=
  match bindings with
  | [] => None
  | (bound, a) :: bindings =>
    if Pos.eqb name bound then Some a else lookup name bindings
  end.

(* [Map.mem]. *)
Definition is_bound {A : Type} (name : positive) (bindings : finite_map A)
    : bool :=
  match lookup name bindings with
  | Some _ => true
  | None => false
  end.

(* [Map.remove]: every binding of the name goes. *)
Definition unbind {A : Type} (name : positive) (bindings : finite_map A)
    : finite_map A :=
  filter (fun binding => negb (Pos.eqb name (fst binding))) bindings.

(* [Map.map]. *)
Definition map_values {A B : Type} (f : A -> B) (bindings : finite_map A)
    : finite_map B :=
  map (fun binding => (fst binding, f (snd binding))) bindings.

(* [Map.keys]: the names bound, each once, the latest bound first. *)
Definition domain {A : Type} (bindings : finite_map A) : list positive :=
  dedup (map fst bindings).

(* The map that binds each of [names] to what [f] gives for it, if it gives
   something. *)
Definition tabulate {A : Type} (f : positive -> option A)
    (names : list positive) : finite_map A :=
  flat_map
    (fun name =>
       match f name with
       | Some a => [(name, a)]
       | None => []
       end)
    names.

(* [Map.bindings]: the same map with one binding for each name bound, the
   one that counts. *)
Definition compact {A : Type} (bindings : finite_map A) : finite_map A :=
  tabulate (fun name => lookup name bindings) (domain bindings).

(* [Map.filter], applied to the bindings that count: a binding that is
   shadowed never comes back. *)
Definition filter_bindings {A : Type} (keep : positive -> A -> bool)
    (bindings : finite_map A) : finite_map A :=
  tabulate
    (fun name =>
       match lookup name bindings with
       | Some a => if keep name a then Some a else None
       | None => None
       end)
    (domain bindings).

(* [Map.merge] without the key: for each name bound by either map, [f] is
   given what the two maps bind it to; [Some c] binds the name to [c], and
   [None] leaves it out. [f] is never applied to [None] and [None]. *)
Definition merge {A B C : Type} (f : option A -> option B -> option C)
    (bindings : finite_map A) (bindings' : finite_map B) : finite_map C :=
  tabulate (fun name => f (lookup name bindings) (lookup name bindings'))
    (dedup (map fst bindings ++ map fst bindings')).

(* [Map.union]: the names bound by either map; a name bound by both is
   bound to [f] of its two values. This is the shape of a meet of
   environments. *)
Definition union_with {A : Type} (f : A -> A -> A)
    (bindings bindings' : finite_map A) : finite_map A :=
  merge
    (fun a a' =>
       match a, a' with
       | Some a, Some a' => Some (f a a')
       | Some a, None => Some a
       | None, a' => a'
       end)
    bindings bindings'.

(* [Map.inter]: the names bound by both maps, each bound to [f] of its
   two values. This is the shape of a join of environments. *)
Definition inter_with {A B C : Type} (f : A -> B -> C)
    (bindings : finite_map A) (bindings' : finite_map B) : finite_map C :=
  merge
    (fun a b =>
       match a, b with
       | Some a, Some b => Some (f a b)
       | _, _ => None
       end)
    bindings bindings'.

(* Two maps bind the same names to the same things. Use this, not [=], to
   say that two maps are the same. *)
Definition map_equal {A : Type} (bindings bindings' : finite_map A) : Prop :=
  ∀ name : positive, lookup name bindings = lookup name bindings'.

(* Everything the first map binds, the second binds to the same thing. *)
Definition map_included {A : Type} (bindings bindings' : finite_map A)
    : Prop :=
  ∀ (name : positive) (a : A),
    lookup name bindings = Some a -> lookup name bindings' = Some a.

(* ======================================================================== *)
(* What the operations do                                                   *)
(* ======================================================================== *)

(* Sets. *)

Definition all_among_statement : Prop :=
  ∀ names allowed : list positive,
    all_among names allowed = true
    <-> (∀ name : positive,
          among name names = true -> among name allowed = true).

Definition among_without_statement : Prop :=
  ∀ (name : positive) (bound names : list positive),
    among name (without bound names)
    = among name names && negb (among name bound).

Definition among_inter_statement : Prop :=
  ∀ (name : positive) (names names' : list positive),
    among name (inter names names') = among name names && among name names'.

Definition among_dedup_statement : Prop :=
  ∀ (name : positive) (names : list positive),
    among name (dedup names) = among name names.

Definition dedup_distinct_statement : Prop :=
  ∀ names : list positive, distinct (dedup names) = true.

(* Maps. *)

Definition lookup_unbind_statement : Prop :=
  ∀ (A : Type) (name removed : positive) (bindings : finite_map A),
    lookup name (unbind removed bindings)
    = if Pos.eqb name removed then None else lookup name bindings.

Definition lookup_map_values_statement : Prop :=
  ∀ (A B : Type) (f : A -> B) (name : positive) (bindings : finite_map A),
    lookup name (map_values f bindings) = option_map f (lookup name bindings).

Definition among_domain_statement : Prop :=
  ∀ (A : Type) (name : positive) (bindings : finite_map A),
    among name (domain bindings) = is_bound name bindings.

Definition domain_distinct_statement : Prop :=
  ∀ (A : Type) (bindings : finite_map A), distinct (domain bindings) = true.

Definition lookup_tabulate_statement : Prop :=
  ∀ (A : Type) (f : positive -> option A) (name : positive)
    (names : list positive),
    lookup name (tabulate f names) = if among name names then f name else None.

Definition lookup_compact_statement : Prop :=
  ∀ (A : Type) (name : positive) (bindings : finite_map A),
    lookup name (compact bindings) = lookup name bindings.

Definition compact_distinct_statement : Prop :=
  ∀ (A : Type) (bindings : finite_map A),
    distinct (map fst (compact bindings)) = true.

Definition lookup_filter_bindings_statement : Prop :=
  ∀ (A : Type) (keep : positive -> A -> bool) (name : positive)
    (bindings : finite_map A),
    lookup name (filter_bindings keep bindings)
    = match lookup name bindings with
      | Some a => if keep name a then Some a else None
      | None => None
      end.

Definition lookup_merge_statement : Prop :=
  ∀ (A B C : Type) (f : option A -> option B -> option C) (name : positive)
    (bindings : finite_map A) (bindings' : finite_map B),
    f None None = None ->
    lookup name (merge f bindings bindings')
    = f (lookup name bindings) (lookup name bindings').

Definition lookup_union_with_statement : Prop :=
  ∀ (A : Type) (f : A -> A -> A) (name : positive)
    (bindings bindings' : finite_map A),
    lookup name (union_with f bindings bindings')
    = match lookup name bindings, lookup name bindings' with
      | Some a, Some a' => Some (f a a')
      | Some a, None => Some a
      | None, a' => a'
      end.

Definition lookup_inter_with_statement : Prop :=
  ∀ (A B C : Type) (f : A -> B -> C) (name : positive)
    (bindings : finite_map A) (bindings' : finite_map B),
    lookup name (inter_with f bindings bindings')
    = match lookup name bindings, lookup name bindings' with
      | Some a, Some b => Some (f a b)
      | _, _ => None
      end.

(* ======================================================================== *)
(* Keys of any type                                                         *)
(* ======================================================================== *)

(* What is above is keyed by names. What follows is the same for keys of
   any type that has an equality test: see "Keys that are not names" in
   the section on this file of README.md in this folder. *)

From Stdlib Require Import ZArith.

(* [eqb] tells whether two keys are equal. The statements below that
   depend on the test assume this of it. *)
Definition decides_equality {K : Type} (eqb : K -> K -> bool) : Prop :=
  ∀ key key' : K, eqb key key' = true <-> key = key'.

(* [Forall] as a function, with [P] fixed outside its recursion, so that
   Rocq accepts it in a recursive definition over a type that holds lists
   or maps of itself. The definitions below that take a test do the same. *)
Definition every {A : Type} (P : A -> Prop) : list A -> Prop :=
  fix every (l : list A) : Prop :=
    match l with
    | [] => True
    | a :: l => P a ∧ every l
    end.

(* [every], as a test. *)
Abbreviation every_b := forallb (only parsing).

Module Keyed.

(* [Map.t]: the first binding of a key is the one that counts. *)
Definition finite_map (K A : Type) : Type := list (K * A).

Section Keys.

Context {K : Type} (eqb : K -> K -> bool).

(* Sets of keys. *)

(* [Set.mem]. *)
Definition among (key : K) (keys : list K) : bool :=
  existsb (eqb key) keys.

(* [Set.subset]. *)
Definition all_among (keys allowed : list K) : bool :=
  forallb (fun key => among key allowed) keys.

(* [Set.diff keys removed]. *)
Definition without (removed keys : list K) : list K :=
  filter (fun key => negb (among key removed)) keys.

(* [Set.inter]. *)
Definition inter (keys keys' : list K) : list K :=
  filter (fun key => among key keys') keys.

(* No key occurs twice. *)
Fixpoint distinct (keys : list K) : bool :=
  match keys with
  | [] => true
  | key :: keys => negb (among key keys) && distinct keys
  end.

(* The same keys, each once: the first occurrence of each is kept. *)
Fixpoint dedup (keys : list K) : list K :=
  match keys with
  | [] => []
  | key :: keys => key :: without [key] (dedup keys)
  end.

(* Two lists are the same set. *)
Definition same_keys (keys keys' : list K) : Prop :=
  ∀ key : K, among key keys = among key keys'.

(* [Set.equal]. *)
Definition same_keys_b (keys keys' : list K) : bool :=
  all_among keys keys' && all_among keys' keys.

(* [Set.is_empty] and [Map.is_empty]: the empty set and the empty map are
   [[]], and nothing else is. *)
Definition is_empty {A : Type} (l : list A) : bool :=
  match l with
  | [] => true
  | _ :: _ => false
  end.

(* [Set.get_singleton]: the key of a set that has exactly one. *)
Definition get_singleton (keys : list K) : option K :=
  match dedup keys with
  | [key] => Some key
  | _ => None
  end.

(* Maps. *)

(* [Map.find_opt]: the first binding of a key. *)
Fixpoint lookup {A : Type} (key : K) (bindings : list (K * A)) : option A :=
  match bindings with
  | [] => None
  | (bound, a) :: bindings =>
    if eqb key bound then Some a else lookup key bindings
  end.

(* [Map.mem]. *)
Definition is_bound {A : Type} (key : K) (bindings : finite_map K A)
    : bool :=
  match lookup key bindings with
  | Some _ => true
  | None => false
  end.

(* [Map.remove]: every binding of the key goes. *)
Definition unbind {A : Type} (key : K) (bindings : finite_map K A)
    : finite_map K A :=
  filter (fun binding => negb (eqb key (fst binding))) bindings.

(* [Map.map]. *)
Definition map_values {A B : Type} (f : A -> B) (bindings : finite_map K A)
    : finite_map K B :=
  map (fun binding => (fst binding, f (snd binding))) bindings.

(* [Map.keys]: the keys bound, each once, the latest bound first. *)
Definition domain {A : Type} (bindings : finite_map K A) : list K :=
  dedup (map fst bindings).

(* The map that binds each of [keys] to what [f] gives for it, if it gives
   something. *)
Definition tabulate {A : Type} (f : K -> option A) (keys : list K)
    : finite_map K A :=
  flat_map
    (fun key =>
       match f key with
       | Some a => [(key, a)]
       | None => []
       end)
    keys.

(* [Map.bindings]: the same map with one binding for each key bound, the
   one that counts. *)
Definition compact {A : Type} (bindings : finite_map K A) : finite_map K A :=
  tabulate (fun key => lookup key bindings) (domain bindings).

(* [Map.filter]. It is the bindings that count that are kept or not: a
   binding that is shadowed never comes back. *)
Definition filter_bindings {A : Type} (keep : K -> A -> bool)
    (bindings : finite_map K A) : finite_map K A :=
  tabulate
    (fun key =>
       match lookup key bindings with
       | Some a => if keep key a then Some a else None
       | None => None
       end)
    (domain bindings).

(* [Map.merge] without the key: for each key bound by either map, [f] is
   given what the two maps bind it to; [Some c] binds the key to [c], and
   [None] leaves it out. If [eqb] decides equality, at least one lookup
   succeeds. *)
Definition merge {A B C : Type} (f : option A -> option B -> option C)
    (bindings : finite_map K A) (bindings' : finite_map K B)
    : finite_map K C :=
  tabulate (fun key => f (lookup key bindings) (lookup key bindings'))
    (dedup (map fst bindings ++ map fst bindings')).

(* [Map.union]: the keys of either, those of both combined by [f]. *)
Definition union_with {A : Type} (f : A -> A -> A)
    (bindings bindings' : finite_map K A) : finite_map K A :=
  merge
    (fun a a' =>
       match a, a' with
       | Some a, Some a' => Some (f a a')
       | Some a, None => Some a
       | None, a' => a'
       end)
    bindings bindings'.

(* [Map.inter]: the keys of both, combined by [f]. *)
Definition inter_with {A B C : Type} (f : A -> B -> C)
    (bindings : finite_map K A) (bindings' : finite_map K B)
    : finite_map K C :=
  merge
    (fun a b =>
       match a, b with
       | Some a, Some b => Some (f a b)
       | _, _ => None
       end)
    bindings bindings'.

(* Two maps bind the same keys to the same things. This, and not [=], is
   when two maps are the same. *)
Definition map_equal {A : Type} (bindings bindings' : finite_map K A)
    : Prop :=
  ∀ key : K, lookup key bindings = lookup key bindings'.

(* Everything the first map binds, the second binds to the same thing. *)
Definition map_included {A : Type} (bindings bindings' : finite_map K A)
    : Prop :=
  ∀ (key : K) (a : A),
    lookup key bindings = Some a -> lookup key bindings' = Some a.

(* [Map.get_singleton]: the binding of a map that binds exactly one
   key. *)
Definition get_singleton_binding {A : Type} (bindings : finite_map K A)
    : option (K * A) :=
  match compact bindings with
  | [binding] => Some binding
  | _ => None
  end.

(* Going through a map. The four definitions below ask something only of
   the bindings that count, those that [lookup] finds. The two propositions
   go through every pair of the list, for the reason given at [every]. *)

(* [Map.for_all], as a proposition: [P] holds of every binding. *)
Definition for_all_bindings {A : Type} (P : K -> A -> Prop)
    (bindings : finite_map K A) : Prop :=
  every
    (fun binding =>
       lookup (fst binding) bindings = Some (snd binding)
       -> P (fst binding) (snd binding))
    bindings.

(* [P] holds of what the map binds [key] to, if it binds it. *)
Definition at_binding {A : Type} (P : A -> Prop) (key : K)
    (bindings : finite_map K A) : Prop :=
  every
    (fun binding => lookup key bindings = Some (snd binding) -> P (snd binding))
    bindings.

(* [Map.for_all]: [for_all_bindings], as a test. [seen] holds the keys
   already passed, whose bindings shadow those that follow. *)
Definition for_all_bindings_b {A : Type} (p : K -> A -> bool)
    (bindings : finite_map K A) : bool :=
  (fix for_all_bindings_b (seen : list K) (bindings : list (K * A))
       {struct bindings} : bool :=
     match bindings with
     | [] => true
     | (key, a) :: bindings =>
       (among key seen || p key a) && for_all_bindings_b (key :: seen) bindings
     end)
    [] bindings.

(* [at_binding], as a test. *)
Definition at_binding_b {A : Type} (p : A -> bool) (key : K)
    : finite_map K A -> bool :=
  fix at_binding_b (bindings : list (K * A)) : bool :=
    match bindings with
    | [] => true
    | (bound, a) :: bindings =>
      if eqb key bound then p a else at_binding_b bindings
    end.

(* Changing the keys. *)

(* Each pair of a key and a value becomes the pair of [f] of the key and
   [g] of the value. It is meant for an [f] that sends different keys to
   different keys, as a renaming does; otherwise the first pair counts. *)
Definition map_bindings {K' A B : Type} (f : K -> K') (g : A -> B)
    (bindings : finite_map K A) : finite_map K' B :=
  map (fun binding => (f (fst binding), g (snd binding))) bindings.

(* [map_bindings] that leaves what the keys are bound to as it is. *)
Definition map_keys {K' A : Type} (f : K -> K') (bindings : finite_map K A)
    : finite_map K' A :=
  map_bindings f (fun a => a) bindings.

(* Folds that thread a state. *)

(* A fold over the keys given, in their order, with what each of two maps
   binds a key to. *)
Definition fold2_on {A B S : Type} (keys : list K)
    (f : K -> option A -> option B -> S -> S) (m1 : finite_map K A)
    (m2 : finite_map K B) (init : S) : S :=
  List.fold_left
    (fun acc key => f key (lookup key m1) (lookup key m2) acc)
    keys init.

(* The keys of both maps, each once, those of the first map before those
   of the second. These are the keys that [merge] goes through. *)
Definition keys_of_both {A B : Type} (m1 : finite_map K A)
    (m2 : finite_map K B) : list K :=
  dedup (map fst m1 ++ map fst m2).

(* [fold2_on], over the keys of both maps. *)
Definition fold2 {A B S : Type} (f : K -> option A -> option B -> S -> S)
    (m1 : finite_map K A) (m2 : finite_map K B) (init : S) : S :=
  fold2_on (keys_of_both m1 m2) f m1 m2 init.

(* [tabulate] with a state: the keys are taken in order, and [f] is given
   the state that the keys before have left. Where [f] answers [Some a] for
   a key, a binding of the key to [a] is added; [None] adds nothing. *)
Fixpoint tabulate_fold {A S : Type} (f : K -> S -> option A * S)
    (keys : list K) (s : S) : finite_map K A * S :=
  match keys with
  | [] => ([], s)
  | key :: keys =>
    let (a, s) := f key s in
    let (bindings, s) := tabulate_fold f keys s in
    (match a with
     | Some a => (key, a) :: bindings
     | None => bindings
     end,
     s)
  end.

(* [fold2_on] that also builds the map of what [f] answers at each key. It
   is [tabulate_fold] of what the two maps bind each key to
   ([keyed_merge_fold_on_statement]). *)
Definition merge_fold_on {A B C S : Type} (keys : list K)
    (f : K -> option A -> option B -> S -> option C * S)
    (m1 : finite_map K A) (m2 : finite_map K B) (init : S)
    : finite_map K C * S :=
  List.fold_left
    (fun (acc : finite_map K C * S) key =>
       let '(c, s) := f key (lookup key m1) (lookup key m2) (snd acc) in
       (match c with
        | Some c => fst acc ++ [(key, c)]
        | None => fst acc
        end,
        s))
    keys ([], init).

(* [Map.merge] with a state and with the key: [merge_fold_on], over the
   keys of both maps. [f] is asked only for keys that one of the maps
   binds. *)
Definition merge_fold {A B C S : Type}
    (f : K -> option A -> option B -> S -> option C * S)
    (m1 : finite_map K A) (m2 : finite_map K B) (init : S)
    : finite_map K C * S :=
  merge_fold_on (keys_of_both m1 m2) f m1 m2 init.

(* [tabulate_fold] with an [f] that may fail: the fold stops at the first
   key for which [f] answers [None], and then answers [None] itself. *)
Fixpoint tabulate_fold_opt {A S : Type}
    (f : K -> S -> option (option A * S)) (keys : list K) (s : S)
    : option (finite_map K A * S) :=
  match keys with
  | [] => Some ([], s)
  | key :: keys =>
    match f key s with
    | None => None
    | Some (a, s) =>
      match tabulate_fold_opt f keys s with
      | None => None
      | Some (bindings, s) =>
        Some
          (match a with
           | Some a => (key, a) :: bindings
           | None => bindings
           end,
           s)
      end
    end
  end.

(* [tabulate_fold_opt] over the keys given, with what the map binds each
   to; a key that the map does not bind is skipped. *)
Definition filter_map_fold_on {A B S : Type} (keys : list K)
    (f : K -> A -> S -> option (option B * S)) (bindings : finite_map K A)
    (s : S) : option (finite_map K B * S) :=
  tabulate_fold_opt
    (fun key s =>
       match lookup key bindings with
       | Some a => f key a s
       | None => Some (None, s)
       end)
    keys s.

(* [Map.filter_map] with a state and a failure: it goes through [domain]
   of the map, with what [lookup] finds for each key, and fails if [f]
   fails. *)
Definition filter_map_fold {A B S : Type}
    (f : K -> A -> S -> option (option B * S)) (bindings : finite_map K A)
    (s : S) : option (finite_map K B * S) :=
  filter_map_fold_on (domain bindings) f bindings s.

End Keys.

End Keyed.

(* Short names for the four definitions that go through a map, at the
   equality test of names. *)
Abbreviation for_all_bindings := (Keyed.for_all_bindings Pos.eqb).
Abbreviation at_binding := (Keyed.at_binding Pos.eqb).
Abbreviation for_all_bindings_b := (Keyed.for_all_bindings_b Pos.eqb).
Abbreviation at_binding_b := (Keyed.at_binding_b Pos.eqb).

(* ======================================================================== *)
(* What the operations on keys of any type do                               *)
(* ======================================================================== *)

(* The equality tests of names and of integers decide equality. *)

Definition pos_eqb_decides_equality_statement : Prop :=
  decides_equality Pos.eqb.

Definition z_eqb_decides_equality_statement : Prop :=
  decides_equality Z.eqb.

(* Every definition on names in the first half of this file is the one of
   [Keyed] at [positive], with [Pos.eqb] as the test where it takes one. *)
Definition names_are_keys_statement : Prop :=
  among = Keyed.among Pos.eqb
  ∧ all_among = Keyed.all_among Pos.eqb
  ∧ without = Keyed.without Pos.eqb
  ∧ inter = Keyed.inter Pos.eqb
  ∧ distinct = Keyed.distinct Pos.eqb
  ∧ dedup = Keyed.dedup Pos.eqb
  ∧ same_names = Keyed.same_keys Pos.eqb
  ∧ finite_map = Keyed.finite_map positive
  ∧ (∀ A : Type, @lookup A = Keyed.lookup Pos.eqb)
  ∧ (∀ A : Type, @is_bound A = Keyed.is_bound Pos.eqb)
  ∧ (∀ A : Type, @unbind A = Keyed.unbind Pos.eqb)
  ∧ (∀ A B : Type, @map_values A B = Keyed.map_values)
  ∧ (∀ A : Type, @domain A = Keyed.domain Pos.eqb)
  ∧ (∀ A : Type, @tabulate A = Keyed.tabulate)
  ∧ (∀ A : Type, @compact A = Keyed.compact Pos.eqb)
  ∧ (∀ A : Type, @filter_bindings A = Keyed.filter_bindings Pos.eqb)
  ∧ (∀ A B C : Type, @merge A B C = Keyed.merge Pos.eqb)
  ∧ (∀ A : Type, @union_with A = Keyed.union_with Pos.eqb)
  ∧ (∀ A B C : Type, @inter_with A B C = Keyed.inter_with Pos.eqb)
  ∧ (∀ A : Type, @map_equal A = Keyed.map_equal Pos.eqb)
  ∧ (∀ A : Type, @map_included A = Keyed.map_included Pos.eqb).

(* Sets. *)

Definition keyed_among_in_statement : Prop :=
  ∀ (K : Type) (eqb : K -> K -> bool),
    decides_equality eqb ->
    ∀ (key : K) (keys : list K), Keyed.among eqb key keys = true <-> key ∈ keys.

(* The union of two sets is [++]. *)
Definition keyed_among_app_statement : Prop :=
  ∀ (K : Type) (eqb : K -> K -> bool) (key : K) (keys keys' : list K),
    Keyed.among eqb key (keys ++ keys')
    = Keyed.among eqb key keys || Keyed.among eqb key keys'.

Definition keyed_all_among_statement : Prop :=
  ∀ (K : Type) (eqb : K -> K -> bool),
    decides_equality eqb ->
    ∀ keys allowed : list K,
      Keyed.all_among eqb keys allowed = true
      <-> (∀ key : K,
            Keyed.among eqb key keys = true
            -> Keyed.among eqb key allowed = true).

Definition keyed_among_without_statement : Prop :=
  ∀ (K : Type) (eqb : K -> K -> bool),
    decides_equality eqb ->
    ∀ (key : K) (removed keys : list K),
      Keyed.among eqb key (Keyed.without eqb removed keys)
      = Keyed.among eqb key keys && negb (Keyed.among eqb key removed).

Definition keyed_among_inter_statement : Prop :=
  ∀ (K : Type) (eqb : K -> K -> bool),
    decides_equality eqb ->
    ∀ (key : K) (keys keys' : list K),
      Keyed.among eqb key (Keyed.inter eqb keys keys')
      = Keyed.among eqb key keys && Keyed.among eqb key keys'.

Definition keyed_among_dedup_statement : Prop :=
  ∀ (K : Type) (eqb : K -> K -> bool),
    decides_equality eqb ->
    ∀ (key : K) (keys : list K),
      Keyed.among eqb key (Keyed.dedup eqb keys) = Keyed.among eqb key keys.

Definition keyed_dedup_distinct_statement : Prop :=
  ∀ (K : Type) (eqb : K -> K -> bool),
    decides_equality eqb ->
    ∀ keys : list K, Keyed.distinct eqb (Keyed.dedup eqb keys) = true.

Definition keyed_same_keys_b_statement : Prop :=
  ∀ (K : Type) (eqb : K -> K -> bool),
    decides_equality eqb ->
    ∀ keys keys' : list K,
      Keyed.same_keys_b eqb keys keys' = true
      <-> Keyed.same_keys eqb keys keys'.

Definition keyed_is_empty_among_statement : Prop :=
  ∀ (K : Type) (eqb : K -> K -> bool),
    decides_equality eqb ->
    ∀ keys : list K,
      Keyed.is_empty keys = true
      <-> (∀ key : K, Keyed.among eqb key keys = false).

(* [get_singleton] answers [key] exactly when [key] is the only key of the
   set. *)
Definition keyed_get_singleton_statement : Prop :=
  ∀ (K : Type) (eqb : K -> K -> bool),
    decides_equality eqb ->
    ∀ (key : K) (keys : list K),
      Keyed.get_singleton eqb keys = Some key
      <-> (∀ key' : K, Keyed.among eqb key' keys = eqb key' key).

(* Maps. *)

Definition keyed_lookup_unbind_statement : Prop :=
  ∀ (K : Type) (eqb : K -> K -> bool),
    decides_equality eqb ->
    ∀ (A : Type) (key removed : K) (bindings : Keyed.finite_map K A),
      Keyed.lookup eqb key (Keyed.unbind eqb removed bindings)
      = if eqb key removed then None else Keyed.lookup eqb key bindings.

Definition keyed_lookup_map_values_statement : Prop :=
  ∀ (K : Type) (eqb : K -> K -> bool) (A B : Type) (f : A -> B) (key : K)
    (bindings : Keyed.finite_map K A),
    Keyed.lookup eqb key (Keyed.map_values f bindings)
    = option_map f (Keyed.lookup eqb key bindings).

Definition keyed_among_domain_statement : Prop :=
  ∀ (K : Type) (eqb : K -> K -> bool),
    decides_equality eqb ->
    ∀ (A : Type) (key : K) (bindings : Keyed.finite_map K A),
      Keyed.among eqb key (Keyed.domain eqb bindings)
      = Keyed.is_bound eqb key bindings.

Definition keyed_domain_distinct_statement : Prop :=
  ∀ (K : Type) (eqb : K -> K -> bool),
    decides_equality eqb ->
    ∀ (A : Type) (bindings : Keyed.finite_map K A),
      Keyed.distinct eqb (Keyed.domain eqb bindings) = true.

Definition keyed_lookup_tabulate_statement : Prop :=
  ∀ (K : Type) (eqb : K -> K -> bool),
    decides_equality eqb ->
    ∀ (A : Type) (f : K -> option A) (key : K) (keys : list K),
      Keyed.lookup eqb key (Keyed.tabulate f keys)
      = if Keyed.among eqb key keys then f key else None.

Definition keyed_lookup_compact_statement : Prop :=
  ∀ (K : Type) (eqb : K -> K -> bool),
    decides_equality eqb ->
    ∀ (A : Type) (key : K) (bindings : Keyed.finite_map K A),
      Keyed.lookup eqb key (Keyed.compact eqb bindings)
      = Keyed.lookup eqb key bindings.

Definition keyed_compact_distinct_statement : Prop :=
  ∀ (K : Type) (eqb : K -> K -> bool),
    decides_equality eqb ->
    ∀ (A : Type) (bindings : Keyed.finite_map K A),
      Keyed.distinct eqb (map fst (Keyed.compact eqb bindings)) = true.

Definition keyed_lookup_filter_bindings_statement : Prop :=
  ∀ (K : Type) (eqb : K -> K -> bool),
    decides_equality eqb ->
    ∀ (A : Type) (keep : K -> A -> bool) (key : K)
      (bindings : Keyed.finite_map K A),
      Keyed.lookup eqb key (Keyed.filter_bindings eqb keep bindings)
      = match Keyed.lookup eqb key bindings with
        | Some a => if keep key a then Some a else None
        | None => None
        end.

Definition keyed_lookup_merge_statement : Prop :=
  ∀ (K : Type) (eqb : K -> K -> bool),
    decides_equality eqb ->
    ∀ (A B C : Type) (f : option A -> option B -> option C) (key : K)
      (bindings : Keyed.finite_map K A) (bindings' : Keyed.finite_map K B),
      f None None = None ->
      Keyed.lookup eqb key (Keyed.merge eqb f bindings bindings')
      = f (Keyed.lookup eqb key bindings) (Keyed.lookup eqb key bindings').

Definition keyed_lookup_union_with_statement : Prop :=
  ∀ (K : Type) (eqb : K -> K -> bool),
    decides_equality eqb ->
    ∀ (A : Type) (f : A -> A -> A) (key : K)
      (bindings bindings' : Keyed.finite_map K A),
      Keyed.lookup eqb key (Keyed.union_with eqb f bindings bindings')
      = match Keyed.lookup eqb key bindings, Keyed.lookup eqb key bindings'
        with
        | Some a, Some a' => Some (f a a')
        | Some a, None => Some a
        | None, a' => a'
        end.

Definition keyed_lookup_inter_with_statement : Prop :=
  ∀ (K : Type) (eqb : K -> K -> bool),
    decides_equality eqb ->
    ∀ (A B C : Type) (f : A -> B -> C) (key : K)
      (bindings : Keyed.finite_map K A) (bindings' : Keyed.finite_map K B),
      Keyed.lookup eqb key (Keyed.inter_with eqb f bindings bindings')
      = match Keyed.lookup eqb key bindings, Keyed.lookup eqb key bindings'
        with
        | Some a, Some b => Some (f a b)
        | _, _ => None
        end.

Definition keyed_is_empty_lookup_statement : Prop :=
  ∀ (K : Type) (eqb : K -> K -> bool),
    decides_equality eqb ->
    ∀ (A : Type) (bindings : Keyed.finite_map K A),
      Keyed.is_empty bindings = true
      <-> (∀ key : K, Keyed.lookup eqb key bindings = None).

(* [get_singleton_binding] answers the pair of [key] and [a] exactly when
   the map binds [key] to [a] and binds no other key. *)
Definition keyed_get_singleton_binding_statement : Prop :=
  ∀ (K : Type) (eqb : K -> K -> bool),
    decides_equality eqb ->
    ∀ (A : Type) (key : K) (a : A) (bindings : Keyed.finite_map K A),
      Keyed.get_singleton_binding eqb bindings = Some (key, a)
      <-> (∀ key' : K,
            Keyed.lookup eqb key' bindings
            = if eqb key' key then Some a else None).

(* Going through a list or a map. *)

Definition every_in_statement : Prop :=
  ∀ (A : Type) (P : A -> Prop) (l : list A),
    every P l <-> (∀ a : A, a ∈ l -> P a).

Definition every_b_every_statement : Prop :=
  ∀ (A : Type) (p : A -> bool) (l : list A),
    every_b p l = true <-> every (fun a => p a = true) l.

Definition keyed_for_all_bindings_lookup_statement : Prop :=
  ∀ (K : Type) (eqb : K -> K -> bool),
    decides_equality eqb ->
    ∀ (A : Type) (P : K -> A -> Prop) (bindings : Keyed.finite_map K A),
      Keyed.for_all_bindings eqb P bindings
      <-> (∀ (key : K) (a : A),
            Keyed.lookup eqb key bindings = Some a -> P key a).

Definition keyed_at_binding_lookup_statement : Prop :=
  ∀ (K : Type) (eqb : K -> K -> bool) (A : Type) (P : A -> Prop) (key : K)
    (bindings : Keyed.finite_map K A),
    Keyed.at_binding eqb P key bindings
    <-> (∀ a : A, Keyed.lookup eqb key bindings = Some a -> P a).

Definition keyed_for_all_bindings_b_statement : Prop :=
  ∀ (K : Type) (eqb : K -> K -> bool),
    decides_equality eqb ->
    ∀ (A : Type) (p : K -> A -> bool) (bindings : Keyed.finite_map K A),
      Keyed.for_all_bindings_b eqb p bindings = true
      <-> Keyed.for_all_bindings eqb (fun key a => p key a = true) bindings.

Definition keyed_at_binding_b_statement : Prop :=
  ∀ (K : Type) (eqb : K -> K -> bool) (A : Type) (p : A -> bool) (key : K)
    (bindings : Keyed.finite_map K A),
    Keyed.at_binding_b eqb p key bindings = true
    <-> Keyed.at_binding eqb (fun a => p a = true) key bindings.

(* The lookup laws of [for_all_bindings] and [at_binding], on names. *)

Definition for_all_bindings_lookup_statement : Prop :=
  ∀ (A : Type) (P : positive -> A -> Prop) (m : finite_map A),
    for_all_bindings P m
    <-> (∀ (name : positive) (a : A), lookup name m = Some a -> P name a).

Definition at_binding_lookup_statement : Prop :=
  ∀ (A : Type) (P : A -> Prop) (name : positive) (m : finite_map A),
    at_binding P name m <-> (∀ a : A, lookup name m = Some a -> P a).

(* Changing the keys. Most statements below assume an [f] that sends
   different keys to different keys; two say that they hold whatever [f]
   is. *)

Definition keyed_lookup_map_bindings_statement : Prop :=
  ∀ (K K' : Type) (eqb : K -> K -> bool) (eqb' : K' -> K' -> bool),
    decides_equality eqb ->
    decides_equality eqb' ->
    ∀ (A B : Type) (f : K -> K') (g : A -> B),
      (∀ key key' : K, f key = f key' -> key = key') ->
      ∀ (key : K) (bindings : Keyed.finite_map K A),
        Keyed.lookup eqb' (f key) (Keyed.map_bindings f g bindings)
        = option_map g (Keyed.lookup eqb key bindings).

(* The same, for an [f] given with a function [f_inverse] that undoes it,
   as a renaming is: a key that is not [f] of any key is not bound. *)
Definition keyed_lookup_map_bindings_inverse_statement : Prop :=
  ∀ (K K' : Type) (eqb : K -> K -> bool) (eqb' : K' -> K' -> bool),
    decides_equality eqb ->
    decides_equality eqb' ->
    ∀ (A B : Type) (f : K -> K') (f_inverse : K' -> K) (g : A -> B),
      (∀ key : K, f_inverse (f key) = key) ->
      ∀ (key' : K') (bindings : Keyed.finite_map K A),
        Keyed.lookup eqb' key' (Keyed.map_bindings f g bindings)
        = if eqb' (f (f_inverse key')) key'
          then option_map g (Keyed.lookup eqb (f_inverse key') bindings)
          else None.

(* Whatever [f] is, a key that is not [f] of any key is not bound. *)
Definition keyed_lookup_map_bindings_off_image_statement : Prop :=
  ∀ (K K' : Type) (eqb' : K' -> K' -> bool),
    decides_equality eqb' ->
    ∀ (A B : Type) (f : K -> K') (g : A -> B) (key' : K')
      (bindings : Keyed.finite_map K A),
      (∀ key : K, f key <> key') ->
      Keyed.lookup eqb' key' (Keyed.map_bindings f g bindings) = None.

Definition keyed_among_map_statement : Prop :=
  ∀ (K K' : Type) (eqb : K -> K -> bool) (eqb' : K' -> K' -> bool),
    decides_equality eqb ->
    decides_equality eqb' ->
    ∀ f : K -> K',
      (∀ key key' : K, f key = f key' -> key = key') ->
      ∀ (key : K) (keys : list K),
        Keyed.among eqb' (f key) (map f keys) = Keyed.among eqb key keys.

(* Whatever [f] is, the keys that the result binds are [f] of the keys
   that the given map binds. *)
Definition keyed_domain_map_bindings_statement : Prop :=
  ∀ (K K' : Type) (eqb : K -> K -> bool) (eqb' : K' -> K' -> bool),
    decides_equality eqb ->
    decides_equality eqb' ->
    ∀ (A B : Type) (f : K -> K') (g : A -> B)
      (bindings : Keyed.finite_map K A),
      Keyed.same_keys eqb'
        (Keyed.domain eqb' (Keyed.map_bindings f g bindings))
        (map f (Keyed.domain eqb bindings)).

Definition keyed_map_bindings_map_equal_statement : Prop :=
  ∀ (K K' : Type) (eqb : K -> K -> bool) (eqb' : K' -> K' -> bool),
    decides_equality eqb ->
    decides_equality eqb' ->
    ∀ (A B : Type) (f : K -> K') (g : A -> B),
      (∀ key key' : K, f key = f key' -> key = key') ->
      ∀ bindings bindings' : Keyed.finite_map K A,
        Keyed.map_equal eqb bindings bindings' ->
        Keyed.map_equal eqb' (Keyed.map_bindings f g bindings)
          (Keyed.map_bindings f g bindings').

(* Folds that thread a state. *)

Definition keyed_among_keys_of_both_statement : Prop :=
  ∀ (K : Type) (eqb : K -> K -> bool),
    decides_equality eqb ->
    ∀ (A B : Type) (key : K) (m1 : Keyed.finite_map K A)
      (m2 : Keyed.finite_map K B),
      Keyed.among eqb key (Keyed.keys_of_both eqb m1 m2)
      = Keyed.is_bound eqb key m1 || Keyed.is_bound eqb key m2.

Definition keyed_keys_of_both_distinct_statement : Prop :=
  ∀ (K : Type) (eqb : K -> K -> bool),
    decides_equality eqb ->
    ∀ (A B : Type) (m1 : Keyed.finite_map K A) (m2 : Keyed.finite_map K B),
      Keyed.distinct eqb (Keyed.keys_of_both eqb m1 m2) = true.

(* With an [f] that leaves the state alone, [tabulate_fold] is
   [tabulate]. *)
Definition keyed_tabulate_fold_stateless_statement : Prop :=
  ∀ (K A S : Type) (f : K -> option A) (keys : list K) (s : S),
    Keyed.tabulate_fold (fun key s => (f key, s)) keys s
    = (Keyed.tabulate f keys, s).

(* If the keys are distinct, [lookup] of a key in the map that
   [tabulate_fold] makes is what [f] answers for it in the state that the
   keys before it have left. [domain] and [keys_of_both] give distinct keys. *)
Definition keyed_lookup_tabulate_fold_statement : Prop :=
  ∀ (K : Type) (eqb : K -> K -> bool),
    decides_equality eqb ->
    ∀ (A S : Type) (f : K -> S -> option A * S) (before : list K) (key : K)
      (after : list K) (s : S),
      Keyed.distinct eqb (before ++ key :: after) = true ->
      Keyed.lookup eqb key
        (fst (Keyed.tabulate_fold f (before ++ key :: after) s))
      = fst (f key (snd (Keyed.tabulate_fold f before s))).

Definition keyed_lookup_tabulate_fold_other_statement : Prop :=
  ∀ (K : Type) (eqb : K -> K -> bool),
    decides_equality eqb ->
    ∀ (A S : Type) (f : K -> S -> option A * S) (key : K) (keys : list K)
      (s : S),
      Keyed.among eqb key keys = false ->
      Keyed.lookup eqb key (fst (Keyed.tabulate_fold f keys s)) = None.

(* [merge_fold_on] is [tabulate_fold] of what the two maps bind each key
   to, so what is said of [tabulate_fold] is said of it. *)
Definition keyed_merge_fold_on_statement : Prop :=
  ∀ (K : Type) (eqb : K -> K -> bool) (A B C S : Type) (keys : list K)
    (f : K -> option A -> option B -> S -> option C * S)
    (m1 : Keyed.finite_map K A) (m2 : Keyed.finite_map K B) (init : S),
    Keyed.merge_fold_on eqb keys f m1 m2 init
    = Keyed.tabulate_fold
        (fun key => f key (Keyed.lookup eqb key m1) (Keyed.lookup eqb key m2))
        keys init.

(* If the callback chooses the binding from the two lookup results alone
   and returns the state unchanged, [merge_fold] gives [merge] and [init]. *)
Definition keyed_merge_fold_stateless_statement : Prop :=
  ∀ (K : Type) (eqb : K -> K -> bool) (A B C S : Type)
    (f : option A -> option B -> option C) (m1 : Keyed.finite_map K A)
    (m2 : Keyed.finite_map K B) (init : S),
    Keyed.merge_fold eqb (fun _ a b s => (f a b, s)) m1 m2 init
    = (Keyed.merge eqb f m1 m2, init).

(* With an [f] that never fails, [tabulate_fold_opt] is
   [tabulate_fold]. *)
Definition keyed_tabulate_fold_opt_total_statement : Prop :=
  ∀ (K A S : Type) (f : K -> S -> option A * S) (keys : list K) (s : S),
    Keyed.tabulate_fold_opt (fun key s => Some (f key s)) keys s
    = Some (Keyed.tabulate_fold f keys s).

(* Suppose that [I] holds at the start and that each successful step on a
   key given keeps [I] and adds only pairs that satisfy [Q]. Then after a
   fold that succeeds [I] holds, and every pair of the map satisfies [Q]
   and has a key given. *)
Definition keyed_tabulate_fold_opt_invariant_statement : Prop :=
  ∀ (K A S : Type) (f : K -> S -> option (option A * S)) (I : S -> Prop)
    (Q : K -> A -> Prop) (keys : list K) (s s' : S)
    (bindings : Keyed.finite_map K A),
    (∀ (key : K) (s s' : S) (a : option A),
       key ∈ keys ->
       I s ->
       f key s = Some (a, s') ->
       I s' ∧ ∀ a' : A, a = Some a' -> Q key a') ->
    I s ->
    Keyed.tabulate_fold_opt f keys s = Some (bindings, s') ->
    I s'
    ∧ every (fun binding => Q (fst binding) (snd binding)) bindings
    ∧ ∀ key : K, key ∈ map fst bindings -> key ∈ keys.

(* With an [f] that neither fails nor looks at the state,
   [filter_map_fold] binds each key that the map binds to what [f] makes
   of what it was bound to, if it makes something. *)
Definition keyed_filter_map_fold_stateless_statement : Prop :=
  ∀ (K : Type) (eqb : K -> K -> bool) (A B S : Type) (f : K -> A -> option B)
    (bindings : Keyed.finite_map K A) (s : S),
    Keyed.filter_map_fold eqb (fun key a s => Some (f key a, s)) bindings s
    = Some
        (Keyed.tabulate
           (fun key =>
              match Keyed.lookup eqb key bindings with
              | Some a => f key a
              | None => None
              end)
           (Keyed.domain eqb bindings),
         s).
