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

(* Equality of name abstractions, said with the freshness quantifier.

   This file is to be reviewed: [concretion], [concretion_names] and the
   statements, against [equal_abstraction],
   [pattern_match_pair_statement] and
   [pattern_match_well_defined_statement] of
   FlambdaNameAbstractionSpec.v, which they restate, and against
   middle_end/flambda2/nominal/name_abstraction.ml ([pattern_match],
   [pattern_match_pair]), which opens an abstraction at a fresh name.

   [equal_abstraction] says with permutations when two abstractions are
   equal. The statements relate it to the equality of the papers on
   nominal sets, with the quantifier [for_fresh] (И, "for all but finitely
   many names"): the abstraction of a in x equals that of b in y when x
   with a exchanged for c equals y with b exchanged for c, for fresh c.

   For one bound name, [concretion] is the scope with the bound name
   exchanged for a name given. Most statements assume that the types they
   involve obey the laws [nominal]. Two abstractions are then equal
   exactly when their concretions at the same fresh name are equal, and
   with that equality abstractions of one name obey those laws too. For a
   list of bound names, [concretion_names] applies one swap for each position
   present in both lists; the statements assume that the
   bound names are distinct, as in each binder of a well-formed term
   ([binders_distinct]).

   For a function of an opened abstraction that commutes with permutations
   ([equivariant]), the condition of [pattern_match_well_defined_statement]
   that no bound name is free in the result is the freshness condition of
   the papers. If a function [g] of a list of names and an argument is
   equivariant and respects [equal], then for two fresh lists of one
   length its results, each with its list bound, are equal abstractions.

   Urban and Kaliszyk ("General bindings and alpha-equivalence in Nominal
   Isabelle", 2012) define equality with a permutation for several names.
   Nothing here mentions the terms of Flambda 2. Nothing is trusted. The
   proofs are in FlambdaFreshAbstractionProofs.v, which needs no review. *)

From Stdlib Require Import ZArith List.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaContainerTypesSpec FlambdaNominalSpec
  FlambdaNameAbstractionSpec FlambdaFreshQuantifierSpec.
Import ListNotations.
Import Nominal.

(* ======================================================================== *)
(* One bound name                                                           *)
(* ======================================================================== *)

(* The concretion of an abstraction of one name at [fresh]: the scope,
   with the bound name exchanged for [fresh]. *)
Definition concretion {T : Type} (NT : contains_names T)
    (a : name_abstraction positive T) (fresh : positive) : T :=
  apply_renaming NT [(bound a, fresh)] (scope a).

(* At a name not free in the abstraction, the swap of the bound name with
   it opens the abstraction, and [pattern_match] with that swap gives that
   name and the concretion. *)
Definition concretion_pattern_match_statement : Prop :=
  ∀ (T : Type) (NT : contains_names T) (a : name_abstraction positive T)
    (fresh : positive),
    among fresh (free_names_abstraction single_name NT a) = false ->
    opens single_name NT [(bound a, fresh)] a
    ∧ pattern_match single_name NT [(bound a, fresh)] a
      = (fresh, concretion NT a fresh).

(* For one bound name and a scope that obeys [nominal], [equal_abstraction]
   is the equality of the papers: the concretions at the same fresh name are
   equal. *)
Definition equal_abstraction_fresh_statement : Prop :=
  ∀ (T : Type) (NT : contains_names T) (a a' : name_abstraction positive T),
    nominal NT ->
    (equal_abstraction single_name NT a a'
     <-> И fresh, equal NT (concretion NT a fresh) (concretion NT a' fresh)).

(* The fresh name of [equal_abstraction_fresh_statement] may be taken as
   every name free in neither abstraction, or as some such name. *)
Definition equal_abstraction_some_any_statement : Prop :=
  ∀ (T : Type) (NT : contains_names T) (a a' : name_abstraction positive T),
    nominal NT ->
    (equal_abstraction single_name NT a a'
     <-> (∀ fresh : positive,
           among fresh (free_names_abstraction single_name NT a) = false ->
           among fresh (free_names_abstraction single_name NT a') = false ->
           equal NT (concretion NT a fresh) (concretion NT a' fresh)))
    ∧ (equal_abstraction single_name NT a a'
       <-> (∃ fresh : positive,
             among fresh (free_names_abstraction single_name NT a) = false
             ∧ among fresh (free_names_abstraction single_name NT a')
               = false
             ∧ equal NT (concretion NT a fresh) (concretion NT a' fresh))).

(* [pattern_match_pair_statement] for one bound name, with the equality of
   the papers in the place of [equal_abstraction]. *)
Definition pattern_match_pair_fresh_statement : Prop :=
  ∀ (T : Type) (NT : contains_names T) (a a' : name_abstraction positive T)
    (p p' : permutation),
    nominal NT ->
    (И fresh, equal NT (concretion NT a fresh) (concretion NT a' fresh)) ->
    opens single_name NT p a ->
    opens single_name NT p' a' ->
    fst (pattern_match single_name NT p a)
    = fst (pattern_match single_name NT p' a') ->
    equal NT (snd (pattern_match single_name NT p a))
      (snd (pattern_match single_name NT p' a')).

(* The equality of the papers on abstractions of one name, and the
   instance of [contains_names] that has it as its equality; the action
   and the free names are those of [abstraction_names]. *)
Definition equal_at_fresh {T : Type} (NT : contains_names T)
    (a a' : name_abstraction positive T) : Prop :=
  И fresh, equal NT (concretion NT a fresh) (concretion NT a' fresh).

Definition fresh_abstraction_names {T : Type} (NT : contains_names T)
    : contains_names (name_abstraction positive T) :=
  Contains_names (apply_renaming_abstraction single_name NT)
    (free_names_abstraction single_name NT) (equal_at_fresh NT).

Definition fresh_abstraction_nominal_statement : Prop :=
  ∀ (T : Type) (NT : contains_names T),
    nominal NT -> nominal (fresh_abstraction_names NT).

(* ======================================================================== *)
(* A list of bound names                                                    *)
(* ======================================================================== *)

(* The concretion at a list of names: the scope renamed by the swaps of
   each bound name with the name at its position, up to the end of the
   shorter list. *)
Definition concretion_names {T : Type} (NT : contains_names T)
    (a : name_abstraction (list positive) T) (fresh : list positive) : T :=
  apply_renaming NT (combine (bound a) fresh) (scope a).

(* The swaps of [concretion_names] open an abstraction with distinct bound
   names, and [pattern_match] with them gives the names given and the
   concretion, if those are as many, distinct, and not bound or free in it. *)
Definition concretion_names_pattern_match_statement : Prop :=
  ∀ (T : Type) (NT : contains_names T)
    (a : name_abstraction (list positive) T) (fresh : list positive),
    distinct (bound a) = true ->
    length fresh = length (bound a) ->
    distinct_outside
      (bound a ++ free_names_abstraction list_of_names NT a) fresh ->
    opens list_of_names NT (combine (bound a) fresh) a
    ∧ pattern_match list_of_names NT (combine (bound a) fresh) a
      = (fresh, concretion_names NT a fresh).

(* For a scope that obeys [nominal] and lists of distinct bound names,
   [equal_abstraction] is the equality of the papers: the lists have one
   length and the concretions at the same fresh list are equal. *)
(* CR-someday mshinwell: [equal_abstraction] has its freshness form only
   for one name and for a list of names. *)
Definition equal_abstraction_names_fresh_statement : Prop :=
  ∀ (T : Type) (NT : contains_names T)
    (a a' : name_abstraction (list positive) T),
    nominal NT ->
    distinct (bound a) = true ->
    distinct (bound a') = true ->
    (equal_abstraction list_of_names NT a a'
     <-> length (bound a) = length (bound a')
         ∧ И[length (bound a)] fresh,
             equal NT (concretion_names NT a fresh)
               (concretion_names NT a' fresh)).

(* ======================================================================== *)
(* Functions of an opened abstraction                                       *)
(* ======================================================================== *)

(* When the binder and the result obey [nominal] and the function is
   equivariant, the freshness condition of the papers is the condition of
   [pattern_match_well_defined_statement] that no bound name is free. *)
Definition freshness_condition_statement : Prop :=
  ∀ (B T X : Type) (NB : contains_names B) (NT : contains_names T)
    (NX : contains_names X) (f : B * T -> X),
    nominal NB ->
    nominal NX ->
    equivariant (pair_names NB NT) NX f ->
    ((И name,
       ∀ ab : B * T,
         among name (free_names NB (fst ab)) = true ->
         among name (free_names NX (f ab)) = false)
     <-> (∀ (ab : B * T) (name : positive),
           among name (free_names NB (fst ab)) = true ->
           among name (free_names NX (f ab)) = false)).

(* [pattern_match_well_defined_statement], with the freshness condition
   said with the quantifier. *)
Definition pattern_match_well_defined_fresh_statement : Prop :=
  ∀ (B T X : Type) (NB : contains_names B) (NT : contains_names T)
    (NX : contains_names X) (f : B * T -> X)
    (a a' : name_abstraction B T) (p p' : permutation),
    bindable NB ->
    nominal NT ->
    nominal NX ->
    equivariant (pair_names NB NT) NX f ->
    respects_equal (pair_names NB NT) NX f ->
    (И name,
      ∀ ab : B * T,
        among name (free_names NB (fst ab)) = true ->
        among name (free_names NX (f ab)) = false) ->
    equal_abstraction NB NT a a' ->
    opens NB NT p a ->
    opens NB NT p' a' ->
    equal NX (f (pattern_match NB NT p a)) (f (pattern_match NB NT p' a')).

(* Assume nominal scopes and results, and an equivariant function that respects
   equality. If the fresh opening name is never free in the result, applying
   the function to fresh openings of equal abstractions gives equal results. *)
Definition concretion_well_defined_statement : Prop :=
  ∀ (T X : Type) (NT : contains_names T) (NX : contains_names X)
    (f : positive * T -> X) (a a' : name_abstraction positive T),
    nominal NT ->
    nominal NX ->
    equivariant (pair_names single_name NT) NX f ->
    respects_equal (pair_names single_name NT) NX f ->
    (И name, ∀ t : T, among name (free_names NX (f (name, t))) = false) ->
    equal_abstraction single_name NT a a' ->
    И fresh fresh',
      equal NX (f (fresh, concretion NT a fresh))
        (f (fresh', concretion NT a' fresh')).

(* ======================================================================== *)
(* Functions that make fresh names                                          *)
(* ======================================================================== *)

(* A function [g] of a list of names and an argument, equivariant and
   respecting [equal]: for two fresh lists of one length, its results, each
   with its list bound, are equal abstractions. *)
Definition fresh_choice_statement : Prop :=
  ∀ (X Y : Type) (NX : contains_names X) (NY : contains_names Y)
    (g : list positive * X -> Y) (x : X) (count : nat),
    nominal NX ->
    nominal NY ->
    equivariant (pair_names list_of_names NX) NY g ->
    respects_equal (pair_names list_of_names NX) NY g ->
    И[count] names,
      И[count] names',
        equal_abstraction list_of_names NY (create names (g (names, x)))
          (create names' (g (names', x))).
