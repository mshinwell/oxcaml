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

(* Permutations of heap locations and their action on what the machine holds.
   Locations are a third sort of names, beside variables and continuations.

   This file is to be reviewed: the action ([permute_value] and the
   functions after it), the locations of each thing, and the
   statements.

   A location names a cell of the heap, and nothing is meant to depend on
   which number it is. If the heap binds every location of a state,
   [run_permuted_statement] says that a run of the state permuted comes to
   the result of the run permuted by a second permutation, which agrees with
   the first on the locations that the heap binds.

   Locations occur in values, and so in environments, continuations, the
   static environment and the cells of the heap; the heap and the read
   record have locations as keys. Terms and code hold none. A permutation
   ([permutation], a list of swaps) moves every location in a thing and
   nothing else. The locations of a thing ([locations_of_cell] and the
   functions after it) list all those in it, the keys of a heap included.

   The statements: values, cells, heaps, environments, static
   environments, continuations and states, each with its action, its
   locations and [=], obey the laws [nominal]. The action on states has
   inverses and commutes with [rename_state]. Looking up a location in a
   heap or a variable in an environment commutes with the action, and the
   action keeps the kind of a value. A heap permuted binds a location
   permuted exactly where the heap binds the location.

   Nothing is trusted here. The proofs are in FlambdaLocationsProofs.v,
   which needs no review. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlOption OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaContainerTypesSpec
  FlambdaSemanticsSpec FlambdaNominalSpec FlambdaNameAbstractionSpec
  FlambdaEquivarianceSpec FlambdaHeapSpec.
From OxCamlFlambda2 Require Import FlambdaHeapLawsSpec.
Import ListNotations.

(* ======================================================================== *)
(* The action                                                               *)
(* ======================================================================== *)

(* A value: a location is moved, and so are the locations in the values
   that a value holds. *)
Fixpoint permute_value (p : permutation) (v : value) : value :=
  match v with
  | Value_const c => Value_const c
  | Value_closure code slots =>
    Value_closure code
      (map (fun slot => (fst slot, permute_value p (snd slot))) slots)
  | Value_closure_of_set slot decls slots =>
    Value_closure_of_set slot decls
      (map (fun slot => (fst slot, permute_value p (snd slot))) slots)
  | Value_symbol s => Value_symbol s
  | Value_block tag fields => Value_block tag (map (permute_value p) fields)
  | Value_immutable_array elements =>
    Value_immutable_array (map (permute_value p) elements)
  | Value_boxed_number c => Value_boxed_number c
  | Value_location l => Value_location (permute p l)
  | Value_partial_application callee args args_arity =>
    Value_partial_application (permute_value p callee)
      (map (permute_value p) args) args_arity
  end.

(* A cell: its values are moved. The mutability and the tag of a block
   and the kind of an array stay as they are. *)
Definition permute_cell (p : permutation) (c : cell) : cell :=
  match c with
  | Cell_block mut tag fields =>
    Cell_block mut tag (map (permute_value p) fields)
  | Cell_array kind elements =>
    Cell_array kind (map (permute_value p) elements)
  end.

(* A heap: its keys and the values of its cells are moved. *)
Definition permute_heap (p : permutation) (h : heap) : heap :=
  map (fun binding => (permute p (fst binding), permute_cell p (snd binding)))
    h.

(* The read record: the location of each entry is moved. *)
Definition permute_reads (p : permutation) (rd : read_record) : read_record :=
  map (fun entry => (permute p (fst entry), snd entry)) rd.

(* An environment of variables: its values are moved. *)
Definition permute_env (p : permutation) (vars : env) : env :=
  map_values (permute_value p) vars.

(* A statically allocated value: its values are moved. *)
Definition permute_static_value (p : permutation)
    (a : statically_allocated_value) : statically_allocated_value :=
  match a with
  | Static_closure code slots =>
    Static_closure code
      (map (fun slot => (fst slot, permute_value p (snd slot))) slots)
  | Static_closure_of_set slot closure_symbols decls slots =>
    Static_closure_of_set slot closure_symbols decls
      (map (fun slot => (fst slot, permute_value p (snd slot))) slots)
  | Static_block tag fields => Static_block tag (map (permute_value p) fields)
  | Static_boxed_number contents =>
    Static_boxed_number (permute_value p contents)
  | Static_string bytes => Static_string bytes
  | Static_immutable_array elements =>
    Static_immutable_array (map (permute_value p) elements)
  | Static_imported c => Static_imported c
  end.

(* The static environment: its statically allocated values are moved.
   Code holds no location. *)
Definition permute_static_env (p : permutation) (statics : static_env)
    : static_env :=
  Static_env (static_code statics)
    (map_values (permute_static_value p) (static_values statics)).

(* A continuation: the environment of a closure, the continuations that
   it holds and the values kept with it are moved. Handlers hold no
   location. *)
Fixpoint permute_cont_value (p : permutation) (c : cont_value) : cont_value :=
  match c with
  | Closure h vars conts recursive =>
    Closure h (permute_env p vars)
      (map (fun binding => (fst binding, permute_cont_value p (snd binding)))
         conts)
      recursive
  | Outer k => Outer k
  | Extra_args c extra =>
    Extra_args (permute_cont_value p c) (map (permute_value p) extra)
  | Over_application remaining remaining_arity return_arity return_to exn_to =>
    Over_application (map (permute_value p) remaining) remaining_arity
      return_arity (permute_cont_value p return_to)
      (permute_cont_value p exn_to)
  | Return_at kinds return_to =>
    Return_at kinds (permute_cont_value p return_to)
  end.

Definition permute_cont_env (p : permutation) (conts : cont_env) : cont_env :=
  map (fun binding => (fst binding, permute_cont_value p (snd binding))) conts.

(* A state: everything but its expression is moved. *)
Definition permute_state (p : permutation) (s : state) : state :=
  State (state_expr s) (permute_env p (state_vars s))
    (permute_cont_env p (state_conts s))
    (permute_static_env p (state_statics s)) (permute_heap p (state_heap s))
      (permute_reads p (state_reads s)).

(* What a step comes to: the state, or the values, the heap and the read
   record of an exit, are moved. A behaviour: the values and the heap of an
   exit are moved. The continuation of an exit stays as it is. *)
Definition permute_result (p : permutation) (result : step_result)
    : step_result :=
  match result with
  | Step s => Step (permute_state p s)
  | Exit k vs hp rd => Exit k (map (permute_value p) vs) (permute_heap p hp)
    (permute_reads p rd)
  | Undefined => Undefined
  end.

Definition permute_behaviour (p : permutation) (b : behaviour) : behaviour :=
  match b with
  | Exits k vs hp => Exits k (map (permute_value p) vs) (permute_heap p hp)
  | Goes_wrong => Goes_wrong
  | Diverges => Diverges
  end.

(* ======================================================================== *)
(* The locations of a thing                                                 *)
(* ======================================================================== *)

(* The locations of a value are [locations_of_value]. *)

Definition locations_of_cell (c : cell) : list location :=
  flat_map locations_of_value (values_of_cell c).

(* The keys of a heap are among its locations. *)
Definition locations_of_heap (h : heap) : list location :=
  flat_map (fun binding => fst binding :: locations_of_cell (snd binding)) h.

Definition locations_of_reads (rd : read_record) : list location :=
  map fst rd.

Definition locations_of_env (vars : env) : list location :=
  flat_map (fun binding => locations_of_value (snd binding)) vars.

Definition locations_of_static_value (a : statically_allocated_value)
    : list location :=
  flat_map locations_of_value (values_of_static a).

Definition locations_of_static_env (statics : static_env) : list location :=
  flat_map (fun binding => locations_of_static_value (snd binding))
    (static_values statics).

Fixpoint locations_of_cont_value (c : cont_value) : list location :=
  match c with
  | Closure _ vars conts _ =>
    locations_of_env vars
    ++ flat_map (fun binding => locations_of_cont_value (snd binding)) conts
  | Outer _ => []
  | Extra_args c extra =>
    locations_of_cont_value c ++ flat_map locations_of_value extra
  | Over_application remaining _ _ return_to exn_to =>
    flat_map locations_of_value remaining
    ++ locations_of_cont_value return_to ++ locations_of_cont_value exn_to
  | Return_at _ return_to => locations_of_cont_value return_to
  end.

Definition locations_of_cont_env (conts : cont_env) : list location :=
  flat_map (fun binding => locations_of_cont_value (snd binding)) conts.

Definition locations_of_state (s : state) : list location :=
  locations_of_env (state_vars s)
  ++ locations_of_cont_env (state_conts s)
  ++ locations_of_static_env (state_statics s)
  ++ locations_of_heap (state_heap s)
  ++ locations_of_reads (state_reads s).

(* ======================================================================== *)
(* Each is a nominal set                                                    *)
(* ======================================================================== *)

(* For each of the seven types, [contains_names] records the action, the
   list of locations and the equality, which is [=]. *)
Definition value_locations : Nominal.contains_names value :=
  Nominal.Contains_names permute_value locations_of_value eq.

Definition cell_locations : Nominal.contains_names cell :=
  Nominal.Contains_names permute_cell locations_of_cell eq.

Definition heap_locations : Nominal.contains_names heap :=
  Nominal.Contains_names permute_heap locations_of_heap eq.

Definition env_locations : Nominal.contains_names env :=
  Nominal.Contains_names permute_env locations_of_env eq.

Definition static_env_locations : Nominal.contains_names static_env :=
  Nominal.Contains_names permute_static_env locations_of_static_env eq.

Definition cont_value_locations : Nominal.contains_names cont_value :=
  Nominal.Contains_names permute_cont_value locations_of_cont_value eq.

Definition state_locations : Nominal.contains_names state :=
  Nominal.Contains_names permute_state locations_of_state eq.

(* Each obeys the laws [nominal]: among them, a permutation that fixes the
   locations of a thing leaves it as it is, so its locations are its
   support. *)
Definition value_locations_nominal_statement : Prop :=
  Nominal.nominal value_locations.

Definition cell_locations_nominal_statement : Prop :=
  Nominal.nominal cell_locations.

Definition heap_locations_nominal_statement : Prop :=
  Nominal.nominal heap_locations.

Definition env_locations_nominal_statement : Prop :=
  Nominal.nominal env_locations.

Definition static_env_locations_nominal_statement : Prop :=
  Nominal.nominal static_env_locations.

Definition cont_value_locations_nominal_statement : Prop :=
  Nominal.nominal cont_value_locations.

Definition state_locations_nominal_statement : Prop :=
  Nominal.nominal state_locations.

(* The action on states has inverses. *)
Definition permute_state_inverse_statement : Prop :=
  ∀ (p : permutation) (s : state),
    permute_state (inverse_permutation p) (permute_state p s) = s
    ∧ permute_state p (permute_state (inverse_permutation p) s) = s.

(* ======================================================================== *)
(* The two actions                                                          *)
(* ======================================================================== *)

(* A renaming of variables and continuations commutes with a permutation
   of locations: the first moves nothing in a value, the second nothing in
   a term. *)
Definition rename_permute_state_statement : Prop :=
  ∀ (r : renaming) (p : permutation) (s : state),
    rename_state r (permute_state p s) = permute_state p (rename_state r s).

(* ======================================================================== *)
(* Lookups and the action                                                   *)
(* ======================================================================== *)

(* A heap moved binds the location moved to the cell moved. *)
Definition lookup_permute_heap_statement : Prop :=
  ∀ (p : permutation) (h : heap) (l : location),
    lookup (permute p l) (permute_heap p h)
    = option_map (permute_cell p) (lookup l h).

Definition is_bound_permute_heap_statement : Prop :=
  ∀ (p : permutation) (h : heap) (l : location),
    is_bound (permute p l) (permute_heap p h) = is_bound l h.

(* An environment moved binds a variable to its value moved. *)
Definition lookup_permute_env_statement : Prop :=
  ∀ (p : permutation) (vars : env) (x : variable),
    lookup x (permute_env p vars)
    = option_map (permute_value p) (lookup x vars).

(* The kind of a value does not depend on its locations. *)
Definition kind_of_permute_value_statement : Prop :=
  ∀ (p : permutation) (v : value),
    kind_of_value (permute_value p v) = kind_of_value v.
