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

(* Things that contain names, and name abstractions over them: the
   interface of the compiler's nominal/ directory, with its laws.

   This file is to be reviewed, against
   middle_end/flambda2/nominal/contains_names.ml ([contains_names]),
   bindable.ml ([bindable]), name_abstraction.ml and .mli
   ([name_abstraction], [create], [pattern_match]), and the statements.
   In the module [Nominal], for one sort of name:
   - [contains_names]: a type with an action of the permutations
     (FlambdaPermutationSpec.v), free names, and the relation [equal]
     that stands for equality of what its values denote, since Rocq has
     no quotients;
   - [nominal], its laws: [equal] is an equivalence, the permutations
     act as a group, and a permutation that fixes the free names of a
     value gives an [equal] value;
   - a type with no names; a name and a list of names as bindables;
   - a name abstraction, a bindable with a term, and its equality
     ([equal_abstraction]).
   The statements: pairs and abstractions obey the laws; two equal
   abstractions opened at the same names have equal scopes
   ([pattern_match_pair_statement]); a function defined through
   [pattern_match] does not depend on the names that open the
   abstraction ([pattern_match_well_defined_statement]). Nothing here
   mentions the terms of Flambda 2. The proofs are in
   FlambdaNameAbstractionProofs.v, which needs no review. The README.md of
   middle_end/flambda2/rocq/ explains the term to be reviewed. *)

From Stdlib Require Import ZArith List.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaContainerTypesSpec
  FlambdaPermutationSpec.
Import ListNotations.
From OxCamlFlambda2 Require Export FlambdaFreshNameSpec FlambdaPermutationSpec.

(* ======================================================================== *)
(* Things that contain names                                                *)
(* ======================================================================== *)

Module Nominal.

(* [Contains_names.S] for one sort of name, and the relation that stands
   for equality. *)
Record contains_names (T : Type) : Type := Contains_names {
  apply_renaming : permutation -> T -> T;
  free_names : T -> list positive;
  equal : T -> T -> Prop
}.

Arguments Contains_names {T} apply_renaming free_names equal.
Arguments apply_renaming {T} _ _ _.
Arguments free_names {T} _ _.
Arguments equal {T} _ _ _.

(* The laws. *)
Record nominal {T : Type} (N : contains_names T) : Prop := Nominal {
  equal_refl : ∀ t : T, equal N t t;
  equal_sym : ∀ t t' : T, equal N t t' -> equal N t' t;
  equal_trans :
    ∀ t t' t'' : T, equal N t t' -> equal N t' t'' -> equal N t t'';
  apply_renaming_identity :
    ∀ t : T, apply_renaming N identity_permutation t = t;
  apply_renaming_compose :
    ∀ (second first : permutation) (t : T),
      apply_renaming N (compose_permutation second first) t
      = apply_renaming N second (apply_renaming N first t);
  apply_renaming_same :
    ∀ (p p' : permutation) (t : T),
      same_permutation p p' -> apply_renaming N p t = apply_renaming N p' t;
  equal_equivariant :
    ∀ (p : permutation) (t t' : T),
      equal N t t' -> equal N (apply_renaming N p t) (apply_renaming N p t');
  free_names_equivariant :
    ∀ (p : permutation) (t : T) (name : positive),
      among (permute p name) (free_names N (apply_renaming N p t))
      = among name (free_names N t);
  free_names_equal :
    ∀ t t' : T,
      equal N t t' -> same_names (free_names N t) (free_names N t');
  apply_renaming_fixes :
    ∀ (p : permutation) (t : T),
      fixes p (free_names N t) -> equal N (apply_renaming N p t) t
}.

(* [Bindable.S]: names in binding position. They are compared by
   equality, and a permutation is known on them by what it makes of
   them. *)
Record bindable {B : Type} (N : contains_names B) : Prop := Bindable {
  bindable_nominal : nominal N;
  bindable_equal : ∀ b b' : B, equal N b b' <-> b = b';
  bindable_faithful :
    ∀ (p p' : permutation) (b : B) (name : positive),
      apply_renaming N p b = apply_renaming N p' b ->
      among name (free_names N b) = true ->
      permute p name = permute p' name
}.

(* A function is equivariant, and gives equal results on equal
   arguments. *)
Definition equivariant {X Y : Type} (NX : contains_names X)
    (NY : contains_names Y) (f : X -> Y) : Prop :=
  ∀ (p : permutation) (x : X),
    equal NY (f (apply_renaming NX p x)) (apply_renaming NY p (f x)).

Definition respects_equal {X Y : Type} (NX : contains_names X)
    (NY : contains_names Y) (f : X -> Y) : Prop :=
  ∀ x x' : X, equal NX x x' -> equal NY (f x) (f x').

(* Pairs. *)
Definition pair_names {A B : Type} (NA : contains_names A)
    (NB : contains_names B) : contains_names (A * B) :=
  Contains_names
    (fun p ab => (apply_renaming NA p (fst ab), apply_renaming NB p (snd ab)))
    (fun ab => free_names NA (fst ab) ++ free_names NB (snd ab))
    (fun ab ab' => equal NA (fst ab) (fst ab') ∧ equal NB (snd ab) (snd ab')).

(* A type whose values hold no name of the sort: nothing is renamed. *)
Definition no_names (T : Type) : contains_names T :=
  Contains_names (fun _ t => t) (fun _ => []) eq.

(* A name, and a list of names. *)
Definition single_name : contains_names positive :=
  Contains_names permute (fun name => [name]) eq.

Definition list_of_names : contains_names (list positive) :=
  Contains_names (fun p names => map (permute p) names) (fun names => names)
    eq.

(* Name abstractions. *)

(* [Name_abstraction.t], with [create]: the bound names and their scope. *)
Record name_abstraction (B T : Type) : Type := create {
  bound : B;
  scope : T
}.

Arguments create {B T} bound scope.
Arguments bound {B T} _.
Arguments scope {B T} _.

Section Abstraction.

Context {B T : Type}.

Variable NB : contains_names B.

Variable NT : contains_names T.

(* [Name_abstraction.apply_renaming]: bound and free names alike. *)
Definition apply_renaming_abstraction (p : permutation)
    (a : name_abstraction B T) : name_abstraction B T :=
  create (apply_renaming NB p (bound a)) (apply_renaming NT p (scope a)).

(* [Name_abstraction.free_names]: those of the scope that are not
   bound. *)
Definition free_names_abstraction (a : name_abstraction B T)
    : list positive :=
  without (free_names NB (bound a)) (free_names NT (scope a)).

(* A permutation with which an abstraction may be opened: it moves none
   of its free names. The compiler's sends the bound names to fresh
   ones. *)
Definition opens (p : permutation) (a : name_abstraction B T) : Prop :=
  fixes p (free_names_abstraction a).

(* [Name_abstraction.pattern_match]: the bound names and the scope, both
   renamed. It is to be used with a permutation that [opens]. *)
Definition pattern_match (p : permutation) (a : name_abstraction B T)
    : B * T :=
  (apply_renaming NB p (bound a), apply_renaming NT p (scope a)).

(* Two abstractions are the same: opened suitably, they bind the same
   names and their scopes are equal. *)
Definition equal_abstraction (a a' : name_abstraction B T) : Prop :=
  ∃ p p' : permutation,
    opens p a
    ∧ opens p' a'
    ∧ fst (pattern_match p a) = fst (pattern_match p' a')
    ∧ equal NT (snd (pattern_match p a)) (snd (pattern_match p' a')).

Definition abstraction_names : contains_names (name_abstraction B T) :=
  Contains_names apply_renaming_abstraction free_names_abstraction
    equal_abstraction.

End Abstraction.

End Nominal.

Import Nominal.

(* ======================================================================== *)
(* The statements                                                           *)
(* ======================================================================== *)

Definition invents_no_names_statement : Prop :=
  ∀ (X Y : Type) (NX : contains_names X) (NY : contains_names Y)
    (f : X -> Y) (x : X) (name : positive),
    nominal NX ->
    nominal NY ->
    equivariant NX NY f ->
    respects_equal NX NY f ->
    among name (free_names NY (f x)) = true ->
    among name (free_names NX x) = true.

Definition no_names_nominal_statement : Prop :=
  ∀ T : Type, nominal (no_names T).

Definition single_name_bindable_statement : Prop := bindable single_name.

Definition list_of_names_bindable_statement : Prop := bindable list_of_names.

Definition pair_nominal_statement : Prop :=
  ∀ (A B : Type) (NA : contains_names A) (NB : contains_names B),
    nominal NA -> nominal NB -> nominal (pair_names NA NB).

Definition abstraction_nominal_statement : Prop :=
  ∀ (B T : Type) (NB : contains_names B) (NT : contains_names T),
    bindable NB -> nominal NT -> nominal (abstraction_names NB NT).

(* [Name_abstraction.pattern_match_pair]: two equal abstractions, opened
   so that they bind the same names, have equal scopes. *)
Definition pattern_match_pair_statement : Prop :=
  ∀ (B T : Type) (NB : contains_names B) (NT : contains_names T)
    (a a' : name_abstraction B T) (p p' : permutation),
    bindable NB ->
    nominal NT ->
    equal_abstraction NB NT a a' ->
    opens NB NT p a ->
    opens NB NT p' a' ->
    fst (pattern_match NB NT p a) = fst (pattern_match NB NT p' a') ->
    equal NT (snd (pattern_match NB NT p a))
      (snd (pattern_match NB NT p' a')).

(* A function of the bound names and the scope of an abstraction, applied
   to what [pattern_match] gives, does not depend on the permutation that
   opened the abstraction, nor on which of two equal abstractions it was,
   provided it is equivariant, gives equal results on equal arguments,
   and no bound name is free in its result. *)
Definition pattern_match_well_defined_statement : Prop :=
  ∀ (B T X : Type) (NB : contains_names B) (NT : contains_names T)
    (NX : contains_names X) (f : B * T -> X)
    (a a' : name_abstraction B T) (p p' : permutation),
    bindable NB ->
    nominal NT ->
    nominal NX ->
    equivariant (pair_names NB NT) NX f ->
    respects_equal (pair_names NB NT) NX f ->
    (∀ (ab : B * T) (name : positive),
      among name (free_names NB (fst ab)) = true ->
      among name (free_names NX (f ab)) = false) ->
    equal_abstraction NB NT a a' ->
    opens NB NT p a ->
    opens NB NT p' a' ->
    equal NX (f (pattern_match NB NT p a)) (f (pattern_match NB NT p' a')).
