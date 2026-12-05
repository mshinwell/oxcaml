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

(* The relation of the observers is reflexive and transitive, and the
   relation at a list of value slots gives the relation at every list
   in which each of those slots occurs.

   This file is to be reviewed: the statements. It has no definition.

   FlambdaObserversSpec.worlds_observed_by takes a class [O] of what may
   follow a unit. It relates a first world to a second exactly when
   their exits are by the same continuation and, for every continuation
   value [c] of [O], FlambdaObserversSpec.observed_refines relates the
   result of [c] applied in the first world to the result of [c]
   applied in the second. [observed_refines] asks, for each exit of the
   first application, an exit of the second by the same continuation,
   with as many values, equal where either is a constant or a location,
   and a heap that binds the same locations in the same order. It asks
   that the second application exits or goes wrong only if the first
   exits or goes wrong. Where the first application goes wrong, it
   asks nothing of the second.
   FlambdaObserversSpec.worlds_observed is that relation at the class
   of the observers of a list [slots] of value slots
   (FlambdaObserversSpec.observer): a way out, or a handler with no
   variable, no continuation and no recursive handler kept with it,
   whose body has no [Let_static], names no symbol and no code id, and
   projects none of [slots].

   The statements. None asks that a term is well formed or that code
   is closed:
   - the relation between worlds is reflexive and transitive, at every
     class and so at every list of value slots
     (FlambdaRefinesModuloSpec.worlds_reflexive, [worlds_transitive]);
   - so two refinements of states at the relation
     (FlambdaExitWorldSpec.refines_world) compose to one, at the same
     class or the same list;
   - where every slot of [slots] occurs in [slots'], every observer of
     [slots'] is an observer of [slots]. So the relation at [slots],
     between two worlds or between two units under observers
     (FlambdaObserversSpec.refines_under_observers), gives the relation
     at [slots'].
   The proofs are in FlambdaObserversLawsProofs.v. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaValueSpec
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

(* At every class [O], where [worlds_observed_by O] relates a first
   world to a second and the second to a third, it relates the first to
   the third. *)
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

(* Where [s2] refines [s1] and [s3] refines [s2], both with the worlds
   of two exits related by [worlds_observed_by O], [s3] refines [s1]
   with the worlds of two exits related by [worlds_observed_by O]. The
   three states are any states. *)
Definition refines_world_observed_by_trans_statement : Prop :=
  ∀ (O : cont_value -> Prop) (s1 s2 s3 : state),
    refines_world (worlds_observed_by O) s1 s2 ->
    refines_world (worlds_observed_by O) s2 s3 ->
    refines_world (worlds_observed_by O) s1 s3.

(* Where [s2] refines [s1] and [s3] refines [s2], both with the worlds
   of two exits related by [worlds_observed slots], [s3] refines [s1]
   with the worlds of two exits related by [worlds_observed slots]. *)
Definition refines_world_observed_trans_statement : Prop :=
  ∀ (slots : list value_slot) (s1 s2 s3 : state),
    refines_world (worlds_observed slots) s1 s2 ->
    refines_world (worlds_observed slots) s2 s3 ->
    refines_world (worlds_observed slots) s1 s3.

(* ======================================================================== *)
(* Value slots added to the list                                            *)
(* ======================================================================== *)

(* Where every slot of [slots] occurs in [slots'] and
   [worlds_observed slots] relates a first world to a second,
   [worlds_observed slots'] relates the first to the second: an
   observer of [slots'] is an observer of [slots]. At the empty list,
   an observer may project any value slot, and the relation there gives
   the relation at every list. *)
Definition worlds_observed_more_slots_statement : Prop :=
  ∀ (slots slots' : list value_slot) (w w' : exit_world),
    (∀ v : value_slot, v ∈ slots -> v ∈ slots') ->
    worlds_observed slots w w' -> worlds_observed slots' w w'.

(* Where every slot of [slots] occurs in [slots'] and
   [refines_under_observers] at [slots] holds from [source] to
   [target], from a static environment, a heap and a read record, it
   holds at [slots'] from [source] to [target], from the same three. *)
Definition refines_under_observers_more_slots_statement : Prop :=
  ∀ (slots slots' : list value_slot) (statics : static_env) (hp : heap)
    (rd : read_record) (source target : expr),
    (∀ v : value_slot, v ∈ slots -> v ∈ slots') ->
    refines_under_observers slots statics hp rd source target ->
    refines_under_observers slots' statics hp rd source target.
