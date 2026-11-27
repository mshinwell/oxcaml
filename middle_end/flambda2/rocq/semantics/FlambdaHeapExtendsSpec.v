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


(* A heap with more cells: a step does not read a cell that its state
   does not hold.

   This file is to be reviewed: [heap_extends], [state_extends],
   [prim_results_extend] and the two statements.

   It is the lemma that refinement up to locations
   (FlambdaUpToLocationsSpec.v) needs of the machine besides the
   action of a permutation of locations (FlambdaLocationsMachineSpec.v):
   what a state does when its heap has cells more, at locations that
   the state does not hold.

   A heap extends another when it binds every location that the other
   binds, to the same cell; it may bind more ([heap_extends]). A state
   whose heap binds every location that the state holds
   (FlambdaLocationsMachineSpec.state_locations_bound) reads its heap
   only at such locations: a primitive looks up the locations among
   its arguments (FlambdaHeapSpec.exec_prim), and no other step reads
   the heap. So the same state on a heap that extends its heap takes
   the same step ([step_extends_statement]), with one difference: an
   allocation takes its location from all the locations that its heap
   binds (FlambdaHeapSpec.fresh_location), so on the larger heap it
   may take another. The state after on the larger heap then extends
   the state after on the first heap with those two locations
   exchanged, neither of which the first heap bound. The cells more of
   the larger heap remain: the two states after are not necessarily
   the same up to a permutation.

   The premise is of the first state alone. The second heap may bind
   a cell that holds a location that it does not bind: nothing that
   the first state holds reaches that cell.

   The proofs are in FlambdaHeapExtendsProofs.v, which needs no
   review. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlOption OxCamlList.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaMapSpec
  FlambdaValueSpec FlambdaSemanticsSpec FlambdaHeapSpec FlambdaNominalSpec
  FlambdaLocationsSpec FlambdaLocationsPrimitiveSpec
  FlambdaLocationsMachineSpec.
Import ListNotations.

(* The second heap binds every location that the first binds, to the
   same cell. It may bind more. *)
Definition heap_extends (hp hp' : heap) : Prop :=
  ∀ l : location, is_bound l hp = true -> lookup l hp' = lookup l hp.

(* The second state is the first, on a heap that extends its heap. *)
Definition state_extends (s s' : state) : Prop :=
  state_expr s' = state_expr s
  ∧ state_vars s' = state_vars s
  ∧ state_conts s' = state_conts s
  ∧ state_statics s' = state_statics s
  ∧ state_reads s' = state_reads s
  ∧ heap_extends (state_heap s) (state_heap s').

(* What one primitive, run on the same arguments, has done to a heap
   and to a heap that extends it: it has no value on either; or the
   same value, and each heap as it came; or an allocation, on each
   heap at its own fresh location, of the same cell, which holds only
   locations that the first heap bound; or a write, on both of the
   same cell at the same location, which the first heap bound. *)
Definition prim_results_extend (hp hp' : heap)
    (r r' : option (value * heap)) : Prop :=
  match r, r' with
  | None, None => True
  | Some (v, hp1), Some (v', hp1') =>
    (v' = v ∧ hp1 = hp ∧ hp1' = hp')
    ∨ (∃ c : cell,
        v = Value_location (fresh_location hp)
        ∧ v' = Value_location (fresh_location hp')
        ∧ hp1 = (fresh_location hp, c) :: hp
        ∧ hp1' = (fresh_location hp', c) :: hp'
        ∧ locations_bound hp (locations_of_cell c))
    ∨ (∃ (l : location) (c : cell),
        v' = v
        ∧ is_bound l hp = true
        ∧ hp1 = (l, c) :: hp
        ∧ hp1' = (l, c) :: hp')
  | _, _ => False
  end.

(* A primitive reads the heap at the locations among its arguments
   only: where the first heap binds the locations of the arguments, it
   does the same on a heap that extends it. *)
Definition exec_prim_extends_statement : Prop :=
  ∀ (statics : static_env) (hp hp' : heap) (p : prim) (vs : list value),
    heap_extends hp hp' ->
    locations_bound hp (locations_of_values vs) ->
    prim_results_extend hp hp' (exec_prim statics hp p vs)
      (exec_prim statics hp' p vs).

(* A state whose heap binds every location that it holds, and the same
   state on a heap that extends its heap, take the same step: both are
   undefined; or both exit, with the same continuation, values and
   read record, each with its heap; or both step, to two states of
   which the second extends the first moved by a permutation of
   locations. The permutation moves no location that the heap of the
   first state bound before the step: it is the empty one, or the
   exchange of the two locations that an allocation took. The cells
   more of the second heap remain. *)
Definition step_extends_statement : Prop :=
  ∀ s s' : state,
    state_locations_bound s ->
    state_extends s s' ->
    match step s, step s' with
    | Undefined, Undefined => True
    | Exit k vs hp rd, Exit k' vs' hp' rd' =>
      k' = k ∧ vs' = vs ∧ rd' = rd
      ∧ hp = state_heap s ∧ hp' = state_heap s'
    | Step t, Step t' =>
      ∃ p : permutation,
        (∀ l : location,
           is_bound l (state_heap s) = true -> permute p l = l)
        ∧ state_extends (permute_state p t) t'
    | _, _ => False
    end.
