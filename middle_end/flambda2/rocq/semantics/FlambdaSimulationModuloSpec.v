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

   This file is to be reviewed: the five definitions, and the
   statements.

   A simulation is a relation between two states that the machine
   keeps. In each definition the first state is the source and the
   second is the target. FlambdaSemanticsLawsProofs.v,
   FlambdaSimulationProofs.v, FlambdaRoundsProofs.v and
   FlambdaLaggingProofs.v have four ways to conclude
   FlambdaSemanticsSpec.refines from one. They differ in how many steps
   of the source and of the target are matched. Here each of the four
   takes a relation [W] between the worlds that two exits leave
   (FlambdaExitWorldSpec.exit_world), and concludes
   FlambdaExitWorldSpec.refines_world at [W]: every exit of the source
   is answered by an exit of the target, and [W] relates the two worlds;
   and where the target exits or goes wrong, the source exits or goes
   wrong. Nothing is asked of [W]. A fifth way is for two runs that take
   different locations: the relation between states is kept up to a
   permutation of locations, and the conclusion is the refinement
   modulo a renaming
   (FlambdaRefinesModuloRenamingSpec.refines_modulo_renaming).

   The proofs are in FlambdaSimulationModuloProofs.v. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlOption OxCamlList.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaValueSpec
  FlambdaSemanticsSpec FlambdaHeapSpec FlambdaNominalSpec FlambdaLocationsSpec
  FlambdaLocationsMachineSpec FlambdaExitWorldSpec
  FlambdaRefinesModuloRenamingSpec.
Import ListNotations.

(* ======================================================================== *)
(* In step                                                                  *)
(* ======================================================================== *)

(* The two states take one step together. Where the step of the source
   is undefined, nothing is asked. Where the source steps to a state,
   the target steps to a state, and [related] holds of the two. Where
   the source exits, the target exits, and [W] relates the two worlds
   that they leave; the static environment of each world is that of the
   state that exits. *)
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

(* Where every two related states satisfy [answered_in_step], the
   target refines the source at [W], for every two related states. *)
Definition simulation_refines_world_statement : Prop :=
  ∀ (related : state -> state -> Prop)
    (W : exit_world -> exit_world -> Prop),
    (∀ s s' : state, related s s' -> answered_in_step related W s s') ->
    ∀ s s' : state, related s s' -> refines_world W s s'.

(* ======================================================================== *)
(* One step answered by one or more                                         *)
(* ======================================================================== *)

(* One step of the source is answered by the target. Where the step of
   the source is undefined, nothing is asked. Where the source exits,
   the target exits in one step, and [W] relates the two worlds. Where
   the source steps to a state, the target comes in one or more steps
   to a state, and [related] holds of the two. *)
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

(* Where every two related states satisfy [answered_by_steps], the
   target refines the source at [W], for every two related states. *)
Definition stuttering_refines_world_statement : Prop :=
  ∀ (related : state -> state -> Prop)
    (W : exit_world -> exit_world -> Prop),
    (∀ s s' : state, related s s' -> answered_by_steps related W s s') ->
    ∀ s s' : state, related s s' -> refines_world W s s'.

(* ======================================================================== *)
(* Some steps answered by some steps                                        *)
(* ======================================================================== *)

(* The source is run for at most [S n] steps, and the target answers.
   Where the source goes wrong within those steps, nothing is asked.
   Where it exits within those steps, the target exits after some
   steps, and [W] relates the world that the source leaves to the world
   that the target leaves (FlambdaExitWorldSpec.exits_world; a state
   leaves at most one world, and the static environment of a world is
   that of the state that exits). Where the source has come to a state,
   the target comes in one or more steps to a state, and [related]
   holds of the two. *)
Definition round_answered (related : state -> state -> Prop)
    (W : exit_world -> exit_world -> Prop) (n : nat) (s s' : state) : Prop :=
  match run (S n) s with
  | Undefined => True
  | Exit _ _ _ _ =>
    ∃ w w' : exit_world, exits_world s w ∧ exits_world s' w' ∧ W w w'
  | Step t =>
    ∃ (m : nat) (t' : state), run (S m) s' = Step t' ∧ related t t'
  end.

(* Where every two related states satisfy [round_answered] at some
   number, the target refines the source at [W], for every two related
   states. *)
Definition rounds_refines_world_statement : Prop :=
  ∀ (related : state -> state -> Prop)
    (W : exit_world -> exit_world -> Prop),
    (∀ s s' : state,
      related s s' -> ∃ n : nat, round_answered related W n s s') ->
    ∀ s s' : state, related s s' -> refines_world W s s'.

(* ======================================================================== *)
(* A step that the target may not answer                                    *)
(* ======================================================================== *)

(* Here the relation has a number, which bounds the steps that the
   source may take alone before the target next moves. Where the step
   of the source is undefined, nothing is asked. Where the source
   exits, the target exits in one step, and [W] relates the two worlds.
   Where the source steps to a state, either the target steps to a
   state and the two are related at any number, or the target does not
   move and the state of the source is related to it at a smaller
   number. *)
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

(* Where every two states related at a number satisfy
   [answered_or_lags] at that number, the target refines the source at
   [W], for every two states related at any number. *)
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
   locations. Where the step of the source is undefined, nothing is
   asked. Where the source steps to a state, the target steps to a
   state, and [related] holds of the state of the source moved by some
   permutation and the state of the target. Where the source exits,
   the target exits by the same continuation, and the values and the
   heaps of the two exits are the same modulo a renaming
   (FlambdaRefinesModuloRenamingSpec.exits_modulo_renaming). *)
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

(* Take a relation that holds of two states only where the heap of the
   first binds every location that the first holds
   (FlambdaLocationsMachineSpec.state_locations_bound). Where every two
   related states take one step together up to a permutation, the
   second of two related states refines the first modulo a renaming of
   locations. *)
Definition simulation_up_to_renaming_refines_statement : Prop :=
  ∀ related : state -> state -> Prop,
    (∀ s s' : state, related s s' -> state_locations_bound s) ->
    (∀ s s' : state, related s s' -> answered_up_to_renaming related s s') ->
    ∀ s s' : state, related s s' -> refines_modulo_renaming s s'.
