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

(* Five ways to prove a refinement by a simulation, with the worlds of two
   exits related.

   A simulation is a relation between two states, the source and the
   target, that the machine keeps. Four of the ways differ in how many steps
   of the source and of the target are matched. Each takes a relation [W]
   between the worlds of two exits and concludes [refines_world] at [W].
   The fifth way is for two runs that use different locations: the relation
   is kept up to a permutation of locations, and the conclusion is
   [refines_modulo_renaming].

   The README.md of middle_end/flambda2/rocq/ explains the terms refinement
   and world of an exit. The proofs are in FlambdaSimulationModuloProofs.v. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlOption OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaValueSpec
  FlambdaSemanticsSpec FlambdaHeapSpec FlambdaNominalSpec FlambdaLocationsSpec
  FlambdaLocationsMachineSpec FlambdaExitWorldSpec
  FlambdaRefinesModuloRenamingSpec.
Import ListNotations.

(* ======================================================================== *)
(* In step                                                                  *)
(* ======================================================================== *)

(* The two states take one step together. Where the source steps to a
   state, the target steps to a state, and [related] holds of the two. Where
   the source exits, the target exits, and [W] relates the worlds of the two
   exits, each with the static environment of the state that exits. *)
Definition answered_in_step (related : state -> state -> Prop)
    (W : exit_world -> exit_world -> Prop) (s s' : state) : Prop :=
  match step s, step s' with
  | Undefined, _ => True
  | Step t, Step t' => related t t'
  | Exit k vs hp rd, Exit k' vs' hp' rd' =>
    W (Exit_world k vs (state_statics s) hp rd)
      (Exit_world k' vs' (state_statics s') hp' rd')
  | _, _ => False
  end.

(* If every two related states satisfy [answered_in_step], the second of
   every two related states refines the first at [W]. *)
Definition simulation_refines_world_statement : Prop :=
  ∀ (related : state -> state -> Prop)
    (W : exit_world -> exit_world -> Prop),
    (∀ s s' : state, related s s' -> answered_in_step related W s s') ->
    ∀ s s' : state, related s s' -> refines_world W s s'.

(* ======================================================================== *)
(* One step answered by one or more                                         *)
(* ======================================================================== *)

(* One step of the source is answered by the target. Where the source
   exits, the target exits in one step, and [W] relates the two worlds. Where
   the source steps to a state, the target comes in one or more steps to a
   state, and [related] holds of the two. *)
Definition answered_by_steps (related : state -> state -> Prop)
    (W : exit_world -> exit_world -> Prop) (s s' : state) : Prop :=
  match step s with
  | Undefined => True
  | Exit k vs hp rd =>
    ∃ (k' : continuation) (vs' : list value) (hp' : heap)
      (rd' : read_record),
      step s' = Exit k' vs' hp' rd'
      ∧ W (Exit_world k vs (state_statics s) hp rd)
          (Exit_world k' vs' (state_statics s') hp' rd')
  | Step t =>
    ∃ (n : nat) (t' : state), run (S n) s' = Step t' ∧ related t t'
  end.

(* If every two related states satisfy [answered_by_steps], the second of
   every two related states refines the first at [W]. *)
Definition stuttering_refines_world_statement : Prop :=
  ∀ (related : state -> state -> Prop)
    (W : exit_world -> exit_world -> Prop),
    (∀ s s' : state, related s s' -> answered_by_steps related W s s') ->
    ∀ s s' : state, related s s' -> refines_world W s s'.

(* ======================================================================== *)
(* Some steps answered by some steps                                        *)
(* ======================================================================== *)

(* The source is run for at most [S n] steps, and the target answers. Where
   the source exits within those steps, [W] relates the worlds that the two
   states leave ([exits_world]). Where the source comes to a state, the
   target comes in one or more steps to a state, and [related] holds of the
   two. *)
Definition round_answered (related : state -> state -> Prop)
    (W : exit_world -> exit_world -> Prop) (n : nat) (s s' : state) : Prop :=
  match run (S n) s with
  | Undefined => True
  | Exit _ _ _ _ =>
    ∃ w w' : exit_world, exits_world s w ∧ exits_world s' w' ∧ W w w'
  | Step t =>
    ∃ (m : nat) (t' : state), run (S m) s' = Step t' ∧ related t t'
  end.

(* If every two related states satisfy [round_answered] at some number,
   the second of every two related states refines the first at [W]. *)
Definition rounds_refines_world_statement : Prop :=
  ∀ (related : state -> state -> Prop)
    (W : exit_world -> exit_world -> Prop),
    (∀ s s' : state,
      related s s' -> ∃ n : nat, round_answered related W n s s') ->
    ∀ s s' : state, related s s' -> refines_world W s s'.

(* ======================================================================== *)
(* A step that the target may not answer                                    *)
(* ======================================================================== *)

(* The number of the relation bounds the steps that the source may take
   alone before the target next moves. Where the source exits, the target
   exits in one step, and [W] relates the two worlds. Where the source steps
   to a state, either the target steps to a state and the two are related at
   some number, or the target does not move and the state of the source is
   related to it at a smaller number. *)
Definition answered_or_lags (related : nat -> state -> state -> Prop)
    (W : exit_world -> exit_world -> Prop) (n : nat) (s s' : state) : Prop :=
  match step s with
  | Undefined => True
  | Exit k vs hp rd =>
    ∃ (k' : continuation) (vs' : list value) (hp' : heap)
      (rd' : read_record),
      step s' = Exit k' vs' hp' rd'
      ∧ W (Exit_world k vs (state_statics s) hp rd)
          (Exit_world k' vs' (state_statics s') hp' rd')
  | Step t =>
    (∃ (m : nat) (t' : state), step s' = Step t' ∧ related m t t')
    ∨ ∃ m : nat, m < n ∧ related m t s'
  end.

(* If every two states related at a number satisfy [answered_or_lags] at
   that number, the second of every two states related at any number
   refines the first at [W]. *)
Definition lagging_refines_world_statement : Prop :=
  ∀ (related : nat -> state -> state -> Prop)
    (W : exit_world -> exit_world -> Prop),
    (∀ (n : nat) (s s' : state),
      related n s s' -> answered_or_lags related W n s s') ->
    ∀ (n : nat) (s s' : state), related n s s' -> refines_world W s s'.

(* ======================================================================== *)
(* In step, up to a renaming of locations                                   *)
(* ======================================================================== *)

(* The two states take one step together, up to a permutation of
   locations. Where the source steps to a state, the target steps to a
   state, and [related] holds of the state of the source moved by some
   permutation and the state of the target. Where the source exits, the
   target exits by the same continuation, with values and heap the same
   modulo a renaming ([exits_modulo_renaming]). *)
Definition answered_up_to_renaming (related : state -> state -> Prop)
    (s s' : state) : Prop :=
  match step s, step s' with
  | Undefined, _ => True
  | Step t, Step t' =>
    ∃ p : permutation, related (permute_state p t) t'
  | Exit k vs hp _, Exit k' vs' hp' _ =>
    k = k' ∧ exits_modulo_renaming vs hp vs' hp'
  | _, _ => False
  end.

(* The statement assumes that [related] holds only of two states of which
   the first satisfies [state_locations_bound]: its heap binds every location
   that it holds. If every two related states satisfy
   [answered_up_to_renaming], the second of every two related states refines
   the first modulo a renaming of locations. *)
Definition simulation_up_to_renaming_refines_statement : Prop :=
  ∀ related : state -> state -> Prop,
    (∀ s s' : state, related s s' -> state_locations_bound s) ->
    (∀ s s' : state, related s s' -> answered_up_to_renaming related s s') ->
    ∀ s s' : state, related s s' -> refines_modulo_renaming s s'.
