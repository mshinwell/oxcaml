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


(* A step of a state on a heap with more cells than the state's own heap.

   This file is to be reviewed: [heap_extends], [state_extends],
   [prim_results_extend] and the two statements.

   Refinement up to locations (FlambdaUpToLocationsSpec.v) needs this of
   the machine, beside the action of a permutation of locations
   (FlambdaLocationsMachineSpec.v). The README.md of middle_end/flambda2/rocq/
   explains the terms step and refinement up to locations.

   A heap extends another when it binds every location that the other
   binds, to the same cell, and maybe more ([heap_extends]). A state whose
   heap binds every location that the state holds ([state_locations_bound],
   FlambdaLocationsMachineSpec.v) reads its heap only at those locations: a
   primitive looks up the locations among its arguments ([exec_prim],
   FlambdaHeapSpec.v), and no other step reads the heap. So the same state
   on a heap that extends its heap takes the same step
   ([step_extends_statement]), except that an allocation takes its location
   from all the locations that its heap binds ([fresh_location]), and so may
   take another on the larger heap. The state after on the larger heap then
   extends the state after on the first heap with those two locations
   exchanged, neither of which the first heap binds.

   Only the first state has to bind the locations that it holds: the larger
   heap may bind a cell that holds a location that it does not bind, as
   nothing that the first state holds reaches that cell.

   The proofs are in FlambdaHeapExtendsProofs.v. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlOption OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaContainerTypesSpec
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

(* A primitive on a heap and on one that extends it: both fail; the same value,
   each heap unchanged; the same write at a location bound in the first heap; or
   the same cell, its locations bound in the first, at each fresh location. *)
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

(* A primitive reads the heap only at the locations among its arguments:
   if the first heap binds them, the results on it and on a heap that
   extends it are related by [prim_results_extend]. *)
Definition exec_prim_extends_statement : Prop :=
  ∀ (statics : static_env) (hp hp' : heap) (p : prim) (vs : list value),
    heap_extends hp hp' ->
    (* CR-someday mshinwell: This premise leaves out arguments that hold a
       location that the first heap does not bind. *)
    locations_bound hp (locations_of_values vs) ->
    prim_results_extend hp hp' (exec_prim statics hp p vs)
      (exec_prim statics hp' p vs).

(* If [s'] extends [s] and [state_locations_bound s], both are undefined, exit
   with equal continuation, values and reads, or step: the second successor
   extends the first after a permutation fixing every key of [s]'s heap. *)
Definition step_extends_statement : Prop :=
  ∀ s s' : state,
    (* CR-someday mshinwell: This premise leaves out states that hold a
       location that their heap does not bind. *)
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
