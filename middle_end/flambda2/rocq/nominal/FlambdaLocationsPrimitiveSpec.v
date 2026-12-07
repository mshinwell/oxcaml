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

(* The primitives under a permutation of locations.

   This file is to be reviewed: [locations_bound], [binds_location],
   [hidden_entry_heap], and the five statements.

   FlambdaLocationsSpec.v defines how a permutation of locations moves what
   the machine holds. Of the primitives, [eval_prim] does not touch the heap,
   and [exec_prim] reads it, writes it and allocates in it.

   - [eval_prim_permuted_statement]: [eval_prim] commutes with the
     permutation of its arguments and of the static environment, by
     [eval_prim_related_statement].
   - [exec_prim_permuted_exactly_statement]: for every primitive but the two
     that bind a location ([binds_location]), moving the static environment,
     the heap and the arguments by [p] moves what [exec_prim] gives by [p].
   - [exec_prim_permuted_statement]: for every primitive, moving those three
     inputs by [p] moves the result by some [p'] that agrees with [p] on the
     locations that the heap binds. It assumes that the heap binds every
     location of its entries and of the arguments ([locations_bound]).
   - [exec_prim_keeps_locations_bound_statement]: if the heap also binds the
     locations of the static environment, the heap after a primitive binds
     every location that it bound before and every location of its entries
     and of the value.
   - [hidden_entry_statement]: the premise must count the locations of an
     entry that a later write hides, which [memory_closed] does not.

   Nothing is trusted here. The proofs are in
   FlambdaLocationsPrimitiveProofs.v, which needs no review. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlOption OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaContainerTypesSpec
  FlambdaSemanticsSpec FlambdaNominalSpec FlambdaHeapSpec
  FlambdaLocationsSpec.
From OxCamlFlambda2 Require Import FlambdaHeapLawsSpec.
Import ListNotations.

(* ======================================================================== *)
(* A primitive that does not touch the heap                                 *)
(* ======================================================================== *)

Definition eval_prim_permuted_statement : Prop :=
  ∀ (p : permutation) (statics : static_env) (prim : prim)
    (vs : list value),
    eval_prim (permute_static_env p statics) prim (map (permute_value p) vs)
    = option_map (permute_value p) (eval_prim statics prim vs).

(* ======================================================================== *)
(* A primitive that reads the heap or writes it                             *)
(* ======================================================================== *)

(* The value and the heap that a primitive gives, moved. *)
Definition permute_value_and_heap (p : permutation) (result : value * heap)
    : value * heap :=
  (permute_value p (fst result), permute_heap p (snd result)).

(* The primitives that bind a location: the two allocations of
   [exec_heap_primitive]. *)
Definition binds_location (prim : prim) : bool :=
  match prim with
  | Heap (Make_block_with_identity _ _) | Heap (Make_mutable_array _) => true
  | _ => false
  end.

Definition exec_prim_permuted_exactly_statement : Prop :=
  ∀ (p : permutation) (statics : static_env) (h : heap) (prim : prim)
    (vs : list value),
    binds_location prim = false ->
    exec_prim (permute_static_env p statics) (permute_heap p h) prim
      (map (permute_value p) vs)
    = option_map (permute_value_and_heap p) (exec_prim statics h prim vs).

(* ======================================================================== *)
(* Every primitive, up to the choice of a location                          *)
(* ======================================================================== *)

(* The heap binds each of these locations. *)
Definition locations_bound (h : heap) (locations : list location) : Prop :=
  ∀ l : location, l ∈ locations -> is_bound l h = true.

Definition locations_of_values (vs : list value) : list location :=
  flat_map locations_of_value vs.

Definition exec_prim_permuted_statement : Prop :=
  ∀ (p : permutation) (statics : static_env) (h : heap) (prim : prim)
    (vs : list value),
    locations_bound h (locations_of_heap h) ->
    locations_bound h (locations_of_values vs) ->
    ∃ p' : permutation,
      (∀ l : location, is_bound l h = true -> permute p' l = permute p l)
      ∧ exec_prim (permute_static_env p statics) (permute_heap p h) prim
          (map (permute_value p) vs)
        = option_map (permute_value_and_heap p')
            (exec_prim statics h prim vs).

(* A primitive keeps the premise of [exec_prim_permuted_statement] if the
   heap also binds the locations of the static environment. The heap after
   it then binds the locations of the value. *)
Definition exec_prim_keeps_locations_bound_statement : Prop :=
  ∀ (statics : static_env) (h h' : heap) (prim : prim) (vs : list value)
    (v : value),
    locations_bound h (locations_of_heap h) ->
    locations_bound h (locations_of_values vs) ->
    locations_bound h (locations_of_static_env statics) ->
    exec_prim statics h prim vs = Some (v, h') ->
    locations_bound h' (locations_of_heap h')
    ∧ locations_bound h' (locations_of_value v)
    ∧ (∀ l : location, is_bound l h = true -> is_bound l h' = true).

(* ======================================================================== *)
(* The premise counts the entries that a write hides                        *)
(* ======================================================================== *)

(* Location 1 bound to a block of no field, in front of an entry that
   binds it to a block whose field is location 2. *)
Definition hidden_entry_heap : heap :=
  [(1%positive, Cell_block Cell_mutable 0 []);
   (1%positive, Cell_block Cell_mutable 0 [Value_location 2%positive])].

(* The heap is closed in the sense of [memory_closed], and its fresh location
   is 2. No permutation relates what the allocation of a block does in it to
   what the allocation does in it moved by the swap of 2 and 5. *)
Definition hidden_entry_statement : Prop :=
  memory_closed empty_static_env hidden_entry_heap
  ∧ ¬ (∃ p' : permutation,
         exec_prim
           (permute_static_env [(2%positive, 5%positive)] empty_static_env)
           (permute_heap [(2%positive, 5%positive)] hidden_entry_heap)
           (Heap (Make_block_with_identity Cell_mutable 0)) []
         = option_map (permute_value_and_heap p')
             (exec_prim empty_static_env hidden_entry_heap
                (Heap (Make_block_with_identity Cell_mutable 0)) [])).
