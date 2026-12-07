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

(* The freshness quantifier: "for all but finitely many names".

   This file is to be reviewed: [for_fresh] and its notation,
   [supports], [propositions], [for_fresh_names], and the statements.
   The compiler has nothing to check it against: it makes a fresh name
   from a counter and states nothing of it. In this order:
   - [И a, P a]: [P a] holds of every name outside some finite list. It
     says "for a fresh [a]" without saying what [a] must be fresh for.
     The letter is the Cyrillic capital I; a blank must follow it;
   - the laws that need no support: introduction, elimination,
     monotonicity, conjunction, and one direction each of disjunction,
     negation, [∀] and [∃]; two names quantified one after the other
     are different names;
   - [supports]: a permutation that fixes some names keeps a predicate.
     With a support, "of every fresh name" and "of some fresh name"
     agree ([some_any_statement]), and two quantified names may be
     exchanged; with none they may not
     ([for_fresh_swap_needs_support_statement]);
   - an equivariant predicate is supported by the free names of its
     argument, in the sense of FlambdaNameAbstractionSpec.v;
   - [И[n] names, P names]: the same for a list of [n] different names.
   The functions that make names are in FlambdaFreshNameSpec.v, which
   this file exports. No statement depends on an axiom. The proofs are
   in FlambdaFreshQuantifierProofs.v, which needs no review. The README.md
   of middle_end/flambda2/rocq/ explains the term equivalent. *)

From Stdlib Require Import ZArith List.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaContainerTypesSpec FlambdaNominalSpec
  FlambdaNameAbstractionSpec.
Import ListNotations.
Import Nominal.
From OxCamlFlambda2 Require Export FlambdaFreshNameSpec.

(* ======================================================================== *)
(* The quantifier                                                           *)
(* ======================================================================== *)

(* [P] holds of every name outside a finite set, a list that bounds the
   exceptions. The list names no support, which is the point of the
   quantifier, and it need not be the names at which [P] fails, so nothing
   asks that [P] be decidable and no law needs the excluded middle. It is
   a proposition: the functions that are extracted take the names to avoid
   and call [fresh_name] or [fresh_names], and the quantifier states what
   is true of their results. Of a [P] with a support, a proof shows [P] of
   one fresh name and uses it of whichever fresh name is at hand
   ([some_any_statement]). *)
Definition for_fresh (P : positive -> Prop) : Prop :=
  ∃ avoid : list positive,
    ∀ name : positive, among name avoid = false -> P name.

(* For Rocq the letter И is a letter and not a symbol, so the notation
   makes it a keyword, as Utf8_core does for the Greek letter of its
   notation for functions; so a blank must follow it. It takes binders as
   [∀] does: [И a b, P] is [И a, И b, P]. A line is measured in
   characters, of which the letter is one. *)
Notation "'И' x .. y , P" :=
  (for_fresh (fun x => .. (for_fresh (fun y => P)) ..))
  (at level 10, x binder, y binder, P at level 200,
   format "'[  ' '[  ' 'И'  x  ..  y ']' ,  '/' P ']'") : type_scope.

(* Introduction: name the finite set. *)
Definition for_fresh_intro_statement : Prop :=
  ∀ (P : positive -> Prop) (avoid : list positive),
    (∀ name : positive, among name avoid = false -> P name) ->
    И name, P name.

(* Elimination: there is a name of which [P] holds, and one outside any
   finite set, there being infinitely many names. *)
Definition for_fresh_elim_statement : Prop :=
  ∀ (P : positive -> Prop) (names : list positive),
    (И name, P name) ->
    ∃ name : positive, among name names = false ∧ P name.

(* Monotonicity, as modus ponens under the quantifier. *)
Definition for_fresh_mono_statement : Prop :=
  ∀ P Q : positive -> Prop,
    (И name, P name -> Q name) -> (И name, P name) -> И name, Q name.

(* ======================================================================== *)
(* The connectives, for any predicate                                       *)
(* ======================================================================== *)

Definition for_fresh_and_statement : Prop :=
  ∀ P Q : positive -> Prop,
    (И name, P name ∧ Q name) <-> (И name, P name) ∧ (И name, Q name).

(* A proposition that does not mention the name. So [И name, True] holds
   and [И name, False] does not. *)
Definition for_fresh_constant_statement : Prop :=
  ∀ Q : Prop, (И _, Q) <-> Q.

Definition for_fresh_or_of_either_statement : Prop :=
  ∀ P Q : positive -> Prop,
    (И name, P name) ∨ (И name, Q name) -> И name, P name ∨ Q name.

Definition for_fresh_not_gives_not_statement : Prop :=
  ∀ P : positive -> Prop, (И name, ~ P name) -> ~ (И name, P name).

Definition for_fresh_forall_statement : Prop :=
  ∀ (X : Type) (P : positive -> X -> Prop),
    (И name, ∀ x : X, P name x) -> ∀ x : X, И name, P name x.

Definition for_fresh_exists_statement : Prop :=
  ∀ (X : Type) (P : positive -> X -> Prop),
    (∃ x : X, И name, P name x) -> И name, ∃ x : X, P name x.

(* A fresh name is outside any finite set given beforehand, and two names
   quantified one after the other differ. *)
Definition for_fresh_avoids_statement : Prop :=
  ∀ names : list positive, И name, among name names = false.

Definition for_fresh_distinct_statement : Prop := И a b, a <> b.

(* ======================================================================== *)
(* Predicates with a support                                                *)
(* ======================================================================== *)

(* The names of [support] support the predicate [P], on a type whose
   values contain names: a permutation that moves none of them keeps
   [P]. *)
Definition supports {X : Type} (N : contains_names X)
    (support : list positive) (P : X -> Prop) : Prop :=
  ∀ (p : permutation) (x : X),
    fixes p support -> P x -> P (apply_renaming N p x).

(* The three readings agree: all but finitely many names; every name
   outside the support; some name outside the support. *)
Definition some_any_statement : Prop :=
  ∀ (support : list positive) (P : positive -> Prop),
    supports single_name support P ->
    ((И name, P name)
     <-> (∀ name : positive, among name support = false -> P name))
    ∧ ((И name, P name)
       <-> (∃ name : positive, among name support = false ∧ P name)).

(* The connectives that need it. *)
Definition for_fresh_or_statement : Prop :=
  ∀ (support support' : list positive) (P Q : positive -> Prop),
    supports single_name support P ->
    supports single_name support' Q ->
    ((И name, P name ∨ Q name) <-> (И name, P name) ∨ (И name, Q name)).

Definition for_fresh_not_statement : Prop :=
  ∀ (support : list positive) (P : positive -> Prop),
    supports single_name support P ->
    ((И name, ~ P name) <-> ~ (И name, P name)).

Definition for_fresh_impl_statement : Prop :=
  ∀ (support support' : list positive) (P Q : positive -> Prop),
    supports single_name support P ->
    supports single_name support' Q ->
    ((И name, P name -> Q name) <-> ((И name, P name) -> И name, Q name)).

(* Two quantified names: any two different names outside the support. So
   the order in which they are quantified does not matter. *)
Definition for_fresh_two_statement : Prop :=
  ∀ (support : list positive) (P : positive * positive -> Prop),
    supports (pair_names single_name single_name) support P ->
    ((И a b, P (a, b))
     <-> (∀ a b : positive,
           among a support = false -> among b support = false -> a <> b ->
           P (a, b))).

Definition for_fresh_swap_statement : Prop :=
  ∀ (support : list positive) (P : positive * positive -> Prop),
    supports (pair_names single_name single_name) support P ->
    ((И a b, P (a, b)) <-> (И b a, P (a, b))).

(* Without a support the order matters: a predicate that looks at the
   order of names. *)
Definition for_fresh_swap_needs_support_statement : Prop :=
  (И a b, (a < b)%positive) ∧ ~ (И b a, (a < b)%positive).

(* ======================================================================== *)
(* Equivariant predicates                                                   *)
(* ======================================================================== *)

(* The propositions contain no names, and are the same when
   equivalent. *)
Definition propositions : contains_names Prop :=
  Contains_names (fun _ P => P) (fun _ => []) iff.

Definition propositions_nominal_statement : Prop := nominal propositions.

(* An equivariant predicate of two things that contain names is
   supported, at a value of the second, by the free names of that value.
   The first may be a name or a list of names. *)
Definition equivariant_supports_statement : Prop :=
  ∀ (B X : Type) (NB : contains_names B) (N : contains_names X)
    (R : B * X -> Prop) (x : X),
    nominal NB ->
    nominal N ->
    equivariant (pair_names NB N) propositions R ->
    respects_equal (pair_names NB N) propositions R ->
    supports NB (free_names N x) (fun b => R (b, x)).

Definition some_any_nominal_statement : Prop :=
  ∀ (X : Type) (N : contains_names X) (R : positive * X -> Prop) (x : X),
    nominal N ->
    equivariant (pair_names single_name N) propositions R ->
    respects_equal (pair_names single_name N) propositions R ->
    ((И name, R (name, x))
     <-> (∀ name : positive,
           among name (free_names N x) = false -> R (name, x)))
    ∧ ((И name, R (name, x))
       <-> (∃ name : positive,
             among name (free_names N x) = false ∧ R (name, x))).

(* ======================================================================== *)
(* Several fresh names                                                      *)
(* ======================================================================== *)

(* [P] holds of every list of [count] different names outside a finite
   set. *)
Definition for_fresh_names (count : nat) (P : list positive -> Prop)
    : Prop :=
  ∃ avoid : list positive,
    ∀ names : list positive,
      length names = count -> distinct_outside avoid names -> P names.

Notation "'И' [ n ] x , P" := (for_fresh_names n (fun x => P))
  (at level 10, x name, P at level 200,
   format "'[  ' '[  ' 'И' [ n ]  x ']' ,  '/' P ']'") : type_scope.

(* Elimination: such a list can be had outside any finite set. *)
Definition for_fresh_names_elim_statement : Prop :=
  ∀ (count : nat) (P : list positive -> Prop) (avoid : list positive),
    (И[count] names, P names) ->
    ∃ names : list positive,
      length names = count ∧ distinct_outside avoid names ∧ P names.

(* No name, and one name more. *)
Definition for_fresh_names_none_statement : Prop :=
  ∀ P : list positive -> Prop, (И[0] names, P names) <-> P [].

Definition for_fresh_names_next_statement : Prop :=
  ∀ (count : nat) (P : list positive -> Prop),
    (И[S count] names, P names) ->
    И name, И[count] names, P (name :: names).

(* For a predicate with a support the three readings agree, and the
   quantifier is the one for a single name, repeated. *)
Definition some_any_names_statement : Prop :=
  ∀ (count : nat) (support : list positive) (P : list positive -> Prop),
    supports list_of_names support P ->
    ((И[count] names, P names)
     <-> (∀ names : list positive,
           length names = count -> distinct_outside support names ->
           P names))
    ∧ ((И[count] names, P names)
       <-> (∃ names : list positive,
             length names = count
             ∧ distinct_outside support names
             ∧ P names)).

Definition for_fresh_names_iterated_statement : Prop :=
  ∀ (count : nat) (support : list positive) (P : list positive -> Prop),
    supports list_of_names support P ->
    ((И[S count] names, P names)
     <-> И name, И[count] names, P (name :: names)).

Definition some_any_names_nominal_statement : Prop :=
  ∀ (count : nat) (X : Type) (N : contains_names X)
    (R : list positive * X -> Prop) (x : X),
    nominal N ->
    equivariant (pair_names list_of_names N) propositions R ->
    respects_equal (pair_names list_of_names N) propositions R ->
    ((И[count] names, R (names, x))
     <-> (∀ names : list positive,
           length names = count ->
           distinct_outside (free_names N x) names ->
           R (names, x)))
    ∧ ((И[count] names, R (names, x))
       <-> (∃ names : list positive,
             length names = count
             ∧ distinct_outside (free_names N x) names
             ∧ R (names, x))).
