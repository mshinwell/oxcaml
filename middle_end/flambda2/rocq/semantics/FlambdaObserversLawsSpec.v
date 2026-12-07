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

(* Laws of the relations [worlds_observed] and [worlds_observed_by].

   [worlds_observed_by O] is [worlds_observed] with the observers replaced
   by a class [O] of continuation values. The README.md of
   middle_end/flambda2/rocq/ explains the terms statement, world of an exit,
   refines and observer.

   The statements:
   - [worlds_observed_by O] and [worlds_observed slots] are reflexive and
     transitive ([worlds_reflexive], [worlds_transitive]);
   - so two refinements at either relation ([refines_world]) compose;
   - where every slot of [slots] occurs in [slots'], [worlds_observed] and
     [refines_under_observers] at [slots] give the same at [slots'].
   The proofs are in FlambdaObserversLawsProofs.v. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaValueSpec
  FlambdaSemanticsSpec FlambdaHeapSpec FlambdaExitWorldSpec
  FlambdaRefinesModuloSpec FlambdaObserversSpec.
Import ListNotations.

(* ======================================================================== *)
(* Reflexive and transitive                                                 *)
(* ======================================================================== *)

(* At every class [O], [worlds_observed_by O] relates every world to
   itself. *)
Definition worlds_observed_by_reflexive_statement : Prop :=
  ∀ O : cont_value -> Prop, worlds_reflexive (worlds_observed_by O).

(* At every class [O], [worlds_observed_by O] is transitive. *)
Definition worlds_observed_by_transitive_statement : Prop :=
  ∀ O : cont_value -> Prop, worlds_transitive (worlds_observed_by O).

(* For every list [slots] of value slots, [worlds_observed slots] is
   reflexive and transitive. *)
Definition worlds_observed_reflexive_statement : Prop :=
  ∀ slots : list value_slot, worlds_reflexive (worlds_observed slots).

Definition worlds_observed_transitive_statement : Prop :=
  ∀ slots : list value_slot, worlds_transitive (worlds_observed slots).

(* ======================================================================== *)
(* Two refinements compose                                                  *)
(* ======================================================================== *)

(* Where [s2] refines [s1] and [s3] refines [s2], both with the worlds of
   their exits related by [worlds_observed_by O], [s3] refines [s1] in the
   same way. *)
Definition refines_world_observed_by_trans_statement : Prop :=
  ∀ (O : cont_value -> Prop) (s1 s2 s3 : state),
    refines_world (worlds_observed_by O) s1 s2 ->
    refines_world (worlds_observed_by O) s2 s3 ->
    refines_world (worlds_observed_by O) s1 s3.

(* The same, at [worlds_observed slots]. *)
Definition refines_world_observed_trans_statement : Prop :=
  ∀ (slots : list value_slot) (s1 s2 s3 : state),
    refines_world (worlds_observed slots) s1 s2 ->
    refines_world (worlds_observed slots) s2 s3 ->
    refines_world (worlds_observed slots) s1 s3.

(* ======================================================================== *)
(* Value slots added to the list                                            *)
(* ======================================================================== *)

(* Where every slot of [slots] occurs in [slots'], [worlds_observed slots]
   gives [worlds_observed slots'], as an observer of [slots'] is an observer
   of [slots]. So the relation at the empty list gives it at every list. *)
Definition worlds_observed_more_slots_statement : Prop :=
  ∀ (slots slots' : list value_slot) (w w' : exit_world),
    (∀ v : value_slot, v ∈ slots -> v ∈ slots') ->
    worlds_observed slots w w' -> worlds_observed slots' w w'.

(* Where every slot of [slots] occurs in [slots'], [refines_under_observers]
   at [slots] gives it at [slots'], from the same static environment, heap
   and read record. *)
Definition refines_under_observers_more_slots_statement : Prop :=
  ∀ (slots slots' : list value_slot) (statics : static_env) (hp : heap)
    (rd : read_record) (source target : expr),
    (∀ v : value_slot, v ∈ slots -> v ∈ slots') ->
    refines_under_observers slots statics hp rd source target ->
    refines_under_observers slots' statics hp rd source target.
