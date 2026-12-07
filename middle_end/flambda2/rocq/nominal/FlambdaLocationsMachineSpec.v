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

(* The machine under a permutation of locations.

   This file is to be reviewed: [state_locations_bound],
   [result_locations_bound], and the statements.

   FlambdaLocationsSpec.v defines the action of a permutation of locations
   on a state, and FlambdaLocationsPrimitiveSpec.v says how the primitives
   go through it. This file says how a step of [step], a run and a
   behaviour go through it. A step that allocates chooses a location
   ([fresh_location]), and that choice does not commute with a permutation.
   So the statements say that the result from the state moved by [p] is the
   result from the state itself, moved by some [p'] that agrees with [p] on
   every location that the heap of the state binds before the step or run.

   The statements assume [state_locations_bound]: the heap of the state
   binds every location of the state, including those of the entries of the
   heap and of the read record. FlambdaLocationsPrimitiveSpec.v says why
   this is needed, and why it counts the entries that a later write hides.
   A state that holds no location satisfies it, as does the state that a
   unit starts from, and a step, a run and the action keep it.

   Only a [Let] can change the heap. It calls [exec_named], which gives the
   same value and heap as [heap_exec_named] and leaves the read record
   unchanged. The two statements about [heap_exec_named] are what the case
   of a [Let] relies on.

   Nothing is trusted here. The proofs are in
   FlambdaLocationsMachineProofs.v, which needs no review. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlOption OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaContainerTypesSpec
  FlambdaSemanticsSpec FlambdaNominalSpec FlambdaHeapSpec
  FlambdaHeapExecNamedSpec FlambdaLocationsSpec FlambdaLocationsPrimitiveSpec.
From OxCamlFlambda2 Require Import FlambdaHeapLawsSpec.
Import ListNotations.

(* ======================================================================== *)
(* The premise                                                              *)
(* ======================================================================== *)

(* The heap of the state binds every location of the state. *)
(* CR-someday mshinwell: [state_locations_bound] leaves out the states whose
   heap does not bind every location of the state, even at a step that is
   not a [Let], where the equation holds with [p'] equal to [p] without
   this premise. *)
Definition state_locations_bound (s : state) : Prop :=
  locations_bound (state_heap s) (locations_of_state s).

(* The state that a step or a run comes to satisfies [state_locations_bound],
   or, at an exit, its heap binds the locations of the heap, of the values
   and of the read record; and every location that [h] binds is still bound.
   Nothing is asked of an undefined step or run. *)
Definition result_locations_bound (h : heap) (result : step_result)
    : Prop :=
  match result with
  | Step s =>
    state_locations_bound s
    ∧ (∀ l : location,
         is_bound l h = true -> is_bound l (state_heap s) = true)
  | Exit _ vs hp rd =>
    locations_bound hp (locations_of_heap hp)
    ∧ locations_bound hp (locations_of_values vs)
    ∧ locations_bound hp (locations_of_reads rd)
    ∧ (∀ l : location, is_bound l h = true -> is_bound l hp = true)
  | Undefined => True
  end.

(* A state that holds no location satisfies [state_locations_bound]. *)
Definition no_location_bound_statement : Prop :=
  ∀ s : state, locations_of_state s = [] -> state_locations_bound s.

(* The action keeps [state_locations_bound]. *)
Definition permute_state_locations_bound_statement : Prop :=
  ∀ (p : permutation) (s : state),
    state_locations_bound s -> state_locations_bound (permute_state p s).

(* A step and a run keep [state_locations_bound]. *)
Definition step_keeps_locations_bound_statement : Prop :=
  ∀ s : state,
    state_locations_bound s ->
    result_locations_bound (state_heap s) (step s).

Definition run_keeps_locations_bound_statement : Prop :=
  ∀ (fuel : nat) (s : state),
    state_locations_bound s ->
    result_locations_bound (state_heap s) (run fuel s).

(* ======================================================================== *)
(* A step, a run and a behaviour, up to the locations allocated             *)
(* ======================================================================== *)

Definition step_permuted_statement : Prop :=
  ∀ (p : permutation) (s : state),
    state_locations_bound s ->
    ∃ p' : permutation,
      (∀ l : location,
         is_bound l (state_heap s) = true -> permute p' l = permute p l)
      ∧ step (permute_state p s) = permute_result p' (step s).

Definition run_permuted_statement : Prop :=
  ∀ (p : permutation) (fuel : nat) (s : state),
    state_locations_bound s ->
    ∃ p' : permutation,
      (∀ l : location,
         is_bound l (state_heap s) = true -> permute p' l = permute p l)
      ∧ run fuel (permute_state p s) = permute_result p' (run fuel s).

Definition behaves_permuted_statement : Prop :=
  ∀ (p : permutation) (s : state) (b : behaviour),
    state_locations_bound s ->
    behaves s b ->
    ∃ p' : permutation,
      (∀ l : location,
         is_bound l (state_heap s) = true -> permute p' l = permute p l)
      ∧ behaves (permute_state p s) (permute_behaviour p' b).

(* ======================================================================== *)
(* What a [Let] runs                                                        *)
(* ======================================================================== *)

(* [heap_exec_named] runs a primitive by [exec_prim] on the heap, and
   anything else by [eval_named], leaving the heap as it came. What a [Let]
   runs, [exec_named], is that with the read record given back as it came. *)
Definition heap_exec_named_permuted_statement : Prop :=
  ∀ (p : permutation) (statics : static_env) (h : heap) (vars : env)
    (defining_expr : named),
    locations_bound h (locations_of_heap h) ->
    locations_bound h (locations_of_env vars) ->
    ∃ p' : permutation,
      (∀ l : location, is_bound l h = true -> permute p' l = permute p l)
      ∧ heap_exec_named (permute_static_env p statics) (permute_heap p h)
          (permute_env p vars) defining_expr
        = option_map (permute_value_and_heap p')
            (heap_exec_named statics h vars defining_expr).

Definition heap_exec_named_keeps_locations_bound_statement : Prop :=
  ∀ (statics : static_env) (h h' : heap) (vars : env)
    (defining_expr : named) (v : value),
    locations_bound h (locations_of_heap h) ->
    locations_bound h (locations_of_env vars) ->
    locations_bound h (locations_of_static_env statics) ->
    heap_exec_named statics h vars defining_expr = Some (v, h') ->
    locations_bound h' (locations_of_heap h')
    ∧ locations_bound h' (locations_of_value v)
    ∧ (∀ l : location, is_bound l h = true -> is_bound l h' = true).
