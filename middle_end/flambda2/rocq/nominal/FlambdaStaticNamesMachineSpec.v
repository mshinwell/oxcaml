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

(* The machine commutes with a renaming of symbols and of code ids.

   This file is to be reviewed: [relabel_world_relation], and the
   statements.

   FlambdaStaticNamesSpec.v has the action of a renaming of symbols and
   of code ids (FlambdaStaticNamesSpec.static_renaming) on a state: on
   its term, the values of its variables, what its continuations stand
   for, its static environment and its heap. The machine
   (FlambdaSemanticsSpec.step) may copy a symbol or a code id. Where it
   tests which name it has, it tests it by equality: of two names, by
   membership in a list, or by a lookup in the static environment. It
   makes none. So a step of a state renamed is the step of the state,
   renamed, by an equation, at every state and every renaming.

   The statements are of the machine [step].

   The equation of the step gives the same of a run, and equivalences
   for a behaviour, for the world that a state leaves at an exit, and
   for [refines] and [equivalent] of two states renamed by one
   renaming; none of these has a premise. Two statements are of
   FlambdaExitWorldSpec.refines_world at a relation [R] between worlds,
   which takes the world of the source first and the world of the
   target second. Where the target refines the source at [R], the
   target renamed refines the source renamed at [R] renamed; and at
   [R] itself, where the renaming keeps [R]. The last statement is of
   one state and the state renamed: the state renamed refines the
   state, with the world that the state leaves related to that world
   renamed.
   The proofs are in FlambdaStaticNamesMachineProofs.v. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlOption OxCamlList.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaMapSpec
  FlambdaValueSpec FlambdaHeapSpec FlambdaStateSpec FlambdaControlFlowSpec
  FlambdaSemanticsSpec FlambdaRunUnderSpec FlambdaExitWorldSpec
  FlambdaNominalSpec FlambdaStaticNamesSpec.
Import ListNotations.

(* ======================================================================== *)
(* A continuation applied, a step and a run                                 *)
(* ======================================================================== *)

(* What a continuation stands for, applied to values under a static
   environment, a heap and a read record: all renamed but the read
   record, which holds no symbol and no code id. *)
Definition apply_cont_value_relabelled_statement : Prop :=
  ∀ (r : static_renaming) (c : cont_value) (vs : list value)
    (statics : static_env) (hp : heap) (rd : read_record),
    apply_cont_value (relabel_cont_value r c) (map (relabel_value r) vs)
      (relabel_static_env r statics) (relabel_heap r hp) rd
    = relabel_step_result r (apply_cont_value c vs statics hp rd).

Definition step_relabelled_statement : Prop :=
  ∀ (r : static_renaming) (s : state),
    step (relabel_state r s) = relabel_step_result r (step s).

Definition run_relabelled_statement : Prop :=
  ∀ (r : static_renaming) (fuel : nat) (s : state),
    run fuel (relabel_state r s) = relabel_step_result r (run fuel s).

(* ======================================================================== *)
(* Behaviours, and the world of an exit                                     *)
(* ======================================================================== *)

(* A state has a behaviour exactly when the state renamed has the
   behaviour renamed. *)
Definition behaves_relabelled_statement : Prop :=
  ∀ (r : static_renaming) (s : state) (b : behaviour),
    behaves (relabel_state r s) (relabel_behaviour r b) <-> behaves s b.

(* What a step comes to has a behaviour
   (FlambdaRunUnderSpec.step_result_behaves) exactly when the result
   renamed has the behaviour renamed. *)
Definition step_result_behaves_relabelled_statement : Prop :=
  ∀ (r : static_renaming) (result : step_result) (b : behaviour),
    step_result_behaves (relabel_step_result r result) (relabel_behaviour r b)
    <-> step_result_behaves result b.

(* A state leaves a world exactly when the state renamed leaves the
   world renamed. *)
Definition exits_world_relabelled_statement : Prop :=
  ∀ (r : static_renaming) (s : state) (w : exit_world),
    exits_world (relabel_state r s) (relabel_exit_world r w)
    <-> exits_world s w.

(* ======================================================================== *)
(* Two states, both renamed                                                 *)
(* ======================================================================== *)

(* FlambdaSemanticsSpec.refines and [equivalent] hold of two states
   exactly when they hold of the two renamed by one renaming. *)
Definition refines_relabelled_statement : Prop :=
  ∀ (r : static_renaming) (source target : state),
    refines (relabel_state r source) (relabel_state r target)
    <-> refines source target.

Definition equivalent_relabelled_statement : Prop :=
  ∀ (r : static_renaming) (s s' : state),
    equivalent (relabel_state r s) (relabel_state r s') <-> equivalent s s'.

(* A relation between worlds, renamed. [R] takes the world of the
   source first and the world of the target second. The relation
   renamed relates exactly the pairs of [R] with both worlds renamed,
   in the same order. *)
Definition relabel_world_relation (r : static_renaming)
    (R : exit_world -> exit_world -> Prop)
    : exit_world -> exit_world -> Prop :=
  fun w w' =>
    ∃ w0 w0' : exit_world,
      R w0 w0'
      ∧ w = relabel_exit_world r w0
      ∧ w' = relabel_exit_world r w0'.

(* Where the target refines the source with the worlds of two exits
   related by [R] (FlambdaExitWorldSpec.refines_world), the target
   renamed refines the source renamed with the worlds related by [R]
   renamed. *)
Definition refines_world_relabelled_statement : Prop :=
  ∀ (r : static_renaming) (R : exit_world -> exit_world -> Prop)
    (source target : state),
    refines_world R source target ->
    refines_world (relabel_world_relation r R) (relabel_state r source)
      (relabel_state r target).

(* Where [R] relates the two worlds renamed for every two worlds that
   it relates, and the target refines the source with the worlds
   related by [R], the target renamed refines the source renamed with
   the worlds related by [R]. *)
Definition refines_world_relabelled_kept_statement : Prop :=
  ∀ (r : static_renaming) (R : exit_world -> exit_world -> Prop)
    (source target : state),
    (∀ w w' : exit_world,
      R w w' -> R (relabel_exit_world r w) (relabel_exit_world r w')) ->
    refines_world R source target ->
    refines_world R (relabel_state r source) (relabel_state r target).

(* ======================================================================== *)
(* A state and the state renamed                                            *)
(* ======================================================================== *)

(* The state renamed refines the state. For each world that the state
   leaves, the state renamed leaves that world renamed. Where the
   state renamed exits or goes wrong, the state exits or goes wrong. *)
Definition relabelled_state_refines_statement : Prop :=
  ∀ (r : static_renaming) (s : state),
    refines_world (fun w w' => w' = relabel_exit_world r w) s
      (relabel_state r s).
