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

(* Extra cells in the starting heap are unchanged at an exit.

   Take a state whose heap binds every location that the state holds,
   and the same state on a second heap that binds every location that
   the first binds, to the same cell, and may bind more: the extra cells.
   [cells_more_exactly_statement] says that the two runs go wrong
   together, diverge together and exit together, and that at two exits
   the second heap is the first moved by a permutation that fixes the
   locations bound by the first heap of the start, with the extra cells
   as they were at the start, and nothing else. Heaps are compared by
   [lookup]. [same_map_equivalent_modulo_renaming_statement] is the case
   of no extra cell.

   The README.md of middle_end/flambda2/rocq/ explains behaviour and exit.
   The proofs are in FlambdaHeapExtendsRunProofs.v. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlOption OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaContainerTypesSpec
  FlambdaValueSpec FlambdaSemanticsSpec FlambdaHeapSpec FlambdaNominalSpec
  FlambdaLocationsSpec FlambdaLocationsMachineSpec FlambdaHeapExtendsSpec
  FlambdaExitWorldSpec FlambdaRefinesModuloRenamingSpec.
Import ListNotations.

(* By [lookup], [h'] is the disjoint union of [h] moved by [q] and the
   extra cells as they were at the start: the cells of [start'] at
   locations that [start] does not bind. [q] fixes every location that
   [start] binds, and [h] still binds it. *)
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

(* The two exits are through the same continuation. One permutation
   takes the values of the first exit to those of the second and relates
   their heaps by [heap_with_cells_more]. *)
Definition worlds_with_cells_more (start start' : heap) (w w' : exit_world)
    : Prop :=
  exit_cont w' = exit_cont w
  ∧ ∃ q : permutation,
      exit_values w' = map (permute_value q) (exit_values w)
      ∧ heap_with_cells_more start start' q (exit_heap w) (exit_heap w').

(* If the heap of [s] binds every location that [s] holds, and [s'] is
   [s] on a heap that extends that heap, the runs of the two go wrong
   together and diverge together. Each exit of either has a matching exit
   of the other, with [worlds_with_cells_more] relating the first to the
   second. *)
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

(* If the heap of a state binds every location that the state holds,
   replacing it with a heap with the same lookups gives a state that is
   equivalent modulo a renaming of locations
   ([equivalent_modulo_renaming]), even if an entry is hidden by a later
   write or the order of the entries differs. *)
Definition same_map_equivalent_modulo_renaming_statement : Prop :=
  ∀ (e : expr) (vars : env) (conts : cont_env) (statics : static_env)
    (hp hp' : heap) (rd : read_record),
    state_locations_bound (State e vars conts statics hp rd) ->
    (∀ l : location, lookup l hp' = lookup l hp) ->
    equivalent_modulo_renaming (State e vars conts statics hp rd)
      (State e vars conts statics hp' rd).
