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

(* How renamings and permutations of locations act on the world of an exit.

   This file is to be reviewed: [rename_exit_world],
   [rename_world_relation], [permute_exit_world],
   [world_locations_bound], and the statements.

   The README.md of middle_end/flambda2/rocq/ explains the terms world of an
   exit, renaming and refinement. This file extends both actions from states
   to exit worlds.

   A renaming renames the continuation of a world and the code of its static
   environment. It has an inverse, and a state leaves a world exactly when
   the renamed state leaves the renamed world. Renaming the source and the
   target keeps [refines_world] with the relation renamed, and with the
   relation itself where the renaming keeps it. Every renaming keeps
   [same_exit], the relation at which [refines_world] is [refines].

   A permutation of locations moves the values of a world, the statically
   allocated values of its static environment, its heap and its read record.
   Suppose the heap of a state binds every location of that state
   ([state_locations_bound]). The world that such a state leaves then has
   every location bound by its heap, and the permuted state leaves the world
   permuted by a second permutation, which agrees with the first on the
   locations that the heap of the state binds. A permutation applied to both
   worlds keeps [same_exit], and the two actions commute.

   Nothing is trusted here. The proofs are in
   FlambdaExitWorldActionsProofs.v, which needs no review. *)

From Stdlib Require Import ZArith List.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaContainerTypesSpec
  FlambdaSemanticsSpec FlambdaNominalSpec FlambdaAlphaSpec
  FlambdaEquivarianceSpec FlambdaHeapSpec FlambdaExitWorldSpec
  FlambdaLocationsSpec FlambdaLocationsPrimitiveSpec
  FlambdaLocationsMachineSpec.
Import ListNotations.

(* ======================================================================== *)
(* A renaming                                                               *)
(* ======================================================================== *)

(* The continuation of the exit and the code of the static environment are
   renamed. The values, the heap and the read record hold no variables or
   continuations. *)
Definition rename_exit_world (r : renaming) (w : exit_world) : exit_world :=
  Exit_world (rename_continuation r (exit_cont w)) (exit_values w)
    (rename_static_env r (exit_statics w)) (exit_heap w) (exit_reads w).

Definition rename_exit_world_inverse_statement : Prop :=
  ∀ (r : renaming) (w : exit_world),
    rename_exit_world (inverse_renaming r) (rename_exit_world r w) = w
    ∧ rename_exit_world r (rename_exit_world (inverse_renaming r) w) = w.

(* A state leaves a world exactly when the renamed state leaves the renamed
   world. *)
Definition exits_world_equivariant_statement : Prop :=
  ∀ (r : renaming) (s : state) (w : exit_world),
    exits_world (rename_state r s) (rename_exit_world r w)
    <-> exits_world s w.

(* It relates [w] and [w'] when [R] relates their renamings by the inverse
   of [r]. *)
Definition rename_world_relation (r : renaming)
    (R : exit_world -> exit_world -> Prop)
    : exit_world -> exit_world -> Prop :=
  fun w w' =>
    R (rename_exit_world (inverse_renaming r) w)
      (rename_exit_world (inverse_renaming r) w').

(* Renaming the source and the target keeps [refines_world], with the
   relation renamed. *)
Definition refines_world_equivariant_statement : Prop :=
  ∀ (r : renaming) (R : exit_world -> exit_world -> Prop)
    (source target : state),
    refines_world R source target ->
    refines_world (rename_world_relation r R) (rename_state r source)
      (rename_state r target).

(* Hence, where the renaming keeps [R], renaming the source and the target
   keeps [refines_world R]. *)
Definition refines_world_kept_statement : Prop :=
  ∀ (r : renaming) (R : exit_world -> exit_world -> Prop)
    (source target : state),
    (∀ w w' : exit_world,
      R w w' -> R (rename_exit_world r w) (rename_exit_world r w')) ->
    refines_world R source target ->
    refines_world R (rename_state r source) (rename_state r target).

(* Every renaming keeps [same_exit]. *)
Definition same_exit_equivariant_statement : Prop :=
  ∀ (r : renaming) (w w' : exit_world),
    same_exit (rename_exit_world r w) (rename_exit_world r w')
    <-> same_exit w w'.

(* ======================================================================== *)
(* A permutation of locations                                               *)
(* ======================================================================== *)

(* The values, the statically allocated values of the static environment,
   the heap and the read record are moved. The continuation of the exit is
   not a location. *)
Definition permute_exit_world (p : permutation) (w : exit_world)
    : exit_world :=
  Exit_world (exit_cont w) (map (permute_value p) (exit_values w))
    (permute_static_env p (exit_statics w)) (permute_heap p (exit_heap w))
      (permute_reads p (exit_reads w)).

(* The heap of the world binds every location of the world. *)
Definition world_locations_bound (w : exit_world) : Prop :=
  locations_bound (exit_heap w)
    (locations_of_values (exit_values w)
     ++ locations_of_static_env (exit_statics w)
     ++ locations_of_heap (exit_heap w)
     ++ locations_of_reads (exit_reads w)).

(* If the heap of a state binds every location of the state, the heap of the
   world that the state leaves binds every location of the world and every
   location that the heap of the state binds. *)
Definition exits_world_keeps_locations_bound_statement : Prop :=
  ∀ (s : state) (w : exit_world),
    state_locations_bound s ->
    exits_world s w ->
    world_locations_bound w
    ∧ (∀ l : location,
         is_bound l (state_heap s) = true -> is_bound l (exit_heap w) = true).

(* For such a state, the state permuted by [p] leaves the world permuted by
   some [p'] that agrees with [p] on the locations that the heap of the state
   binds: a run chooses the locations that it allocates. *)
Definition exits_world_permuted_statement : Prop :=
  ∀ (p : permutation) (s : state) (w : exit_world),
    state_locations_bound s ->
    exits_world s w ->
    ∃ p' : permutation,
      (∀ l : location,
         is_bound l (state_heap s) = true -> permute p' l = permute p l)
      ∧ exits_world (permute_state p s) (permute_exit_world p' w).

(* One permutation, applied to both worlds, keeps [same_exit]. *)
(* CR-someday mshinwell: [refines_world] has no statement, in this file,
   for a permutation of locations applied to the source and the target. *)
Definition same_exit_permuted_statement : Prop :=
  ∀ (p : permutation) (w w' : exit_world),
    same_exit w w' ->
    same_exit (permute_exit_world p w) (permute_exit_world p w').

(* ======================================================================== *)
(* The two actions                                                          *)
(* ======================================================================== *)

(* The two actions commute: a renaming changes no value, and a permutation
   of locations changes no code and no continuation. *)
Definition rename_permute_exit_world_statement : Prop :=
  ∀ (r : renaming) (p : permutation) (w : exit_world),
    rename_exit_world r (permute_exit_world p w)
    = permute_exit_world p (rename_exit_world r w).
