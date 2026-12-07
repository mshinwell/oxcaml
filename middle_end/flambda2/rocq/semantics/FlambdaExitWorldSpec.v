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

(* This file defines exit worlds and refinement by a relation on them.
   The README.md of middle_end/flambda2/rocq/ explains the terms exit,
   refinement and world of an exit.

   [refines] (FlambdaSemanticsSpec.v) asks that two exits have the same
   continuation, values and heap, and does not look at the static
   environment that either run has built; two runs that it relates need not
   build the same one. Some comparisons of exit values need the target's
   static environment: where a value of the second exit is a symbol that
   stands for a value of the first, what the symbol is bound to is in the
   static environment of the second run. Such is the statement of a pass
   that changes values: FlambdaLiftSpec.lift_simulates_statement quantifies
   over the last state of the second run. This file defines [exit_world],
   [exits_world], [refines_world] and [same_exit], the relation of worlds at
   which [refines_world] is [refines]. Its statements are proved in
   FlambdaExitWorldProofs.v. *)

From Stdlib Require Import List.
From OxCamlStdlib Require Import OxCamlLogic.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaValueSpec
  FlambdaSemanticsSpec.
Import ListNotations.

(* ======================================================================== *)
(* What a run leaves at an exit                                             *)
(* ======================================================================== *)

(* The continuation, the values, the heap and the read record of an exit,
   and the static environment of the state that takes the last step. A
   behaviour [Exits] carries the first three but not the read record. *)
Record exit_world : Type := Exit_world {
  exit_cont : continuation;
  exit_values : list value;
  exit_statics : static_env;
  exit_heap : heap;
  exit_reads : read_record
}.

(* Some run of the state reaches a state whose step is the exit of the
   world, and the static environment of the world is that of this last
   state. *)
Definition exits_world (s : state) (w : exit_world) : Prop :=
  ∃ (n : nat) (last : state),
    run n s = Step last
    ∧ step last
      = Exit (exit_cont w) (exit_values w) (exit_heap w) (exit_reads w)
    ∧ state_statics last = exit_statics w.

(* A state exits through a continuation with values and a heap exactly
   when it leaves a world that has them. *)
Definition exits_world_behaves_statement : Prop :=
  ∀ (s : state) (k : continuation) (vs : list value) (hp : heap),
    behaves s (Exits k vs hp)
    <-> ∃ (statics : static_env) (rd : read_record),
          exits_world s (Exit_world k vs statics hp rd).

(* A state leaves at most one world. *)
Definition exits_world_unique_statement : Prop :=
  ∀ (s : state) (w w' : exit_world),
    exits_world s w -> exits_world s w' -> w = w'.

(* ======================================================================== *)
(* Refinement with the worlds of two exits related                          *)
(* ======================================================================== *)

(* Each source exit has a target exit, and [R] relates the source world to
   the target world. If the target exits or goes wrong, the source must
   exit or go wrong. *)
Definition refines_world (R : exit_world -> exit_world -> Prop)
    (source target : state) : Prop :=
  (∀ w : exit_world,
    exits_world source w ->
    ∃ w' : exit_world, exits_world target w' ∧ R w w')
  ∧ (∀ b : behaviour,
      b <> Diverges ->
      behaves target b ->
      behaves source Goes_wrong ∨ ∃ w : exit_world, exits_world source w).

(* The relation at which [refines_world] is [refines]: the same
   continuation, values and heap. Neither the static environments nor the
   read records are compared, as [refines] compares neither. *)
Definition same_exit (w w' : exit_world) : Prop :=
  exit_cont w = exit_cont w'
  ∧ exit_values w = exit_values w'
  ∧ exit_heap w = exit_heap w'.

Definition refines_world_same_statement : Prop :=
  ∀ source target : state,
    refines_world same_exit source target <-> refines source target.

(* Two refinements with related worlds compose, at the composite of the two
   relations. *)
Definition refines_world_trans_statement : Prop :=
  ∀ (R1 R2 : exit_world -> exit_world -> Prop) (s1 s2 s3 : state),
    refines_world R1 s1 s2 ->
    refines_world R2 s2 s3 ->
    refines_world (fun w w'' => ∃ w' : exit_world, R1 w w' ∧ R2 w' w'')
      s1 s3.

(* The relation may be replaced by a larger one. *)
Definition refines_world_weaken_statement : Prop :=
  ∀ (R R' : exit_world -> exit_world -> Prop) (source target : state),
    (∀ w w' : exit_world, R w w' -> R' w w') ->
    refines_world R source target ->
    refines_world R' source target.
