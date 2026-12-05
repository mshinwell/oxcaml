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

(* A run that starts on a heap with cells more: its heap at an exit,
   described exactly.

   This file is to be reviewed: [heap_with_cells_more],
   [worlds_with_cells_more], and the two statements.

   Take a state whose heap binds every location that the state holds,
   and the same state on a second heap that binds every location that
   the first binds, to the same cell, and may bind more.
   FlambdaHeapExtendsSpec.step_extends_statement is about one step of
   the two: where both step, the second state after extends the first
   state after, moved by a permutation; it does not say what else the
   second heap binds. FlambdaUpToLocationsMachineSpec.cells_more_statement
   is about two runs, compared by what the values of an exit reach.
   The first statement here is about two runs and the whole heap: they
   go wrong together, diverge together and exit together, and at two
   exits the second heap is the first, moved by a permutation that
   fixes the locations of the start, with the cells more as they were
   at the start, and nothing else. Heaps are compared by [lookup]. The
   statement is about what the runs come to, and not about which cells
   a run reads or writes on the way.

   The second statement is the case of no cell more. The proofs are in
   FlambdaHeapExtendsRunProofs.v. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlOption OxCamlList.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaMapSpec
  FlambdaValueSpec FlambdaSemanticsSpec FlambdaHeapSpec FlambdaNominalSpec
  FlambdaLocationsSpec FlambdaLocationsMachineSpec FlambdaHeapExtendsSpec
  FlambdaExitWorldSpec FlambdaRefinesModuloRenamingSpec.
Import ListNotations.

(* Two runs start from one state on two heaps: the first on the heap
   [start], the second on the heap [start']. In the statements below
   [start'] extends [start] (FlambdaHeapExtendsSpec.heap_extends), and
   a cell more is a cell at a location that [start'] binds and [start]
   does not bind. At a later point the first run has the heap [h] and
   the second the heap [h']. Heaps are compared by [lookup], which
   returns the first entry at a location: the definition is about the
   cells that a lookup returns, and not about the lists. It says that
   [h'] is exactly [h] moved by the permutation [q], together with the
   cells more as they were at the start. It has four parts. [q] moves
   no location that [start] binds, and [h] still binds every such
   location (to a cell that the first run may have written). [h']
   binds every location that [h] moved by [q] binds, to the same cell.
   At a location that [h] moved does not bind, [h'] has what [start']
   has: the cell more, not moved, or nothing. And [h] moved binds no
   location of a cell more. *)
Definition heap_with_cells_more (start start' : heap) (q : permutation)
    (h h' : heap) : Prop :=
  (∀ l : location,
     is_bound l start = true -> permute q l = l ∧ is_bound l h = true)
  ∧ heap_extends (permute_heap q h) h'
  ∧ (∀ l : location,
       is_bound l (permute_heap q h) = false ->
       lookup l h' = lookup l start')
  ∧ (∀ l : location,
       is_bound l start' = true ->
       is_bound l start = false ->
       is_bound l (permute_heap q h) = false).

(* Two worlds that the two runs leave at their exits
   (FlambdaExitWorldSpec.exit_world): they have the same continuation,
   and one permutation moves the values of the first onto those of the
   second and relates the two heaps as above. The definition does not
   compare the static environments and the read records of the two
   worlds. (A static binding that a run makes may hold a location that
   the run allocated, which may differ between the two runs.) *)
Definition worlds_with_cells_more (start start' : heap) (w w' : exit_world)
    : Prop :=
  exit_cont w' = exit_cont w
  ∧ ∃ q : permutation,
      exit_values w' = map (permute_value q) (exit_values w)
      ∧ heap_with_cells_more start start' q (exit_heap w) (exit_heap w').

(* Take a state [s] whose heap binds every location that the state
   holds (FlambdaLocationsMachineSpec.state_locations_bound: the
   locations in its variables, in what its continuations stand for, in
   its static environment, in every entry of its heap and in its read
   record), and the same state [s'] on a heap that extends its heap
   (FlambdaHeapExtendsSpec.state_extends). Nothing is asked of the
   cells more. Then [s] goes wrong exactly when [s'] does, and diverges
   exactly when [s'] does. For every world that [s] leaves at an exit,
   [s'] leaves a world, and for every world that [s'] leaves, [s]
   leaves a world. In both, [worlds_with_cells_more] holds of the heap
   of [s], the heap of [s'], the world of [s] and the world of [s'], in
   that order. *)
Definition cells_more_exactly_statement : Prop :=
  ∀ s s' : state,
    state_locations_bound s ->
    state_extends s s' ->
    (behaves s Goes_wrong <-> behaves s' Goes_wrong)
    ∧ (behaves s Diverges <-> behaves s' Diverges)
    ∧ (∀ w : exit_world,
        exits_world s w ->
        ∃ w' : exit_world,
          exits_world s' w'
          ∧ worlds_with_cells_more (state_heap s) (state_heap s') w w')
    ∧ (∀ w' : exit_world,
        exits_world s' w' ->
        ∃ w : exit_world,
          exits_world s w
          ∧ worlds_with_cells_more (state_heap s) (state_heap s') w w').

(* Take two states that differ only in their heaps, such that every
   location has the same lookup in both heaps, and the first heap binds
   every location that the first state holds. Then the two states are
   equivalent modulo a renaming of locations
   (FlambdaRefinesModuloRenamingSpec.equivalent_modulo_renaming): one
   goes wrong exactly when the other does, one diverges exactly when
   the other does, and an exit of either is answered by an exit of the
   other with the same continuation and with values and a heap that are
   the same modulo a renaming. So, under that premise, the equivalence
   does not tell apart two heaps of which one has an entry more that a
   later write hides, or has its entries in another order with every
   lookup the same. *)
Definition same_map_equivalent_modulo_renaming_statement : Prop :=
  ∀ (e : expr) (vars : env) (conts : cont_env) (statics : static_env)
    (hp hp' : heap) (rd : read_record),
    state_locations_bound (State e vars conts statics hp rd) ->
    (∀ l : location, lookup l hp' = lookup l hp) ->
    equivalent_modulo_renaming (State e vars conts statics hp rd)
      (State e vars conts statics hp' rd).
