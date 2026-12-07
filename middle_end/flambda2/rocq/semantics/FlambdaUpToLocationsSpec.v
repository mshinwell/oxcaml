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

(* Refinement up to locations: exits compared up to a renaming of locations.

   This file is to be reviewed: [reaches], [exits_up_to_locations],
   [worlds_up_to_locations], [refines_up_to_locations],
   [expr_refines_up_to_locations], and the statements.

   The README.md of middle_end/flambda2/rocq/ explains the terms refinement,
   world of an exit and up to locations. [refines] asks that the heaps of
   two exits be equal; decision D40 is that a refinement sees neither a cell
   that nothing reaches nor the location of a cell.
   [refines_up_to_locations] compares two exits on their continuation, their
   values and the cells that the values reach, up to a permutation of
   locations. A symbol is compared by its name and is not followed, and the
   static environments and the read records are not compared; a comparison
   that follows symbols is the subject of decision D57. [refines] implies
   the relation, and each statement says which of the two it concludes.

   On normal return, a unit that the compiler makes passes its module symbol
   to its return continuation (Closure_conversion.wrap_final_module_block).
   When the unit runs on its own, the relation compares no cell at that exit.

   Of two expressions, the relation is asked only from a state whose heap
   binds every location that occurs in the state
   (FlambdaLocationsMachineSpec.state_locations_bound). The premise is needed
   (FlambdaUpToLocationsMachineSpec.unbound_location_observed_statement).
   The proofs are in FlambdaUpToLocationsProofs.v. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlOption OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaContainerTypesSpec
  FlambdaValueSpec FlambdaSemanticsSpec FlambdaHeapSpec FlambdaNominalSpec
  FlambdaNameAbstractionSpec FlambdaLocationsSpec
  FlambdaLocationsPrimitiveSpec FlambdaLocationsMachineSpec
  FlambdaExitWorldSpec.
Import ListNotations.

(* ======================================================================== *)
(* The comparison of two exits                                              *)
(* ======================================================================== *)

(* The locations that the values [vs] reach in the heap [hp]: those that
   occur in the values, at any depth, and those in the cell of a location
   reached. No symbol is followed. *)
Inductive reaches (hp : heap) (vs : list value) : location -> Prop :=
  | Reaches_value (l : location) :
    l ∈ locations_of_values vs -> reaches hp vs l
  | Reaches_cell (l l' : location) (c : cell) :
    reaches hp vs l ->
    lookup l hp = Some c ->
    l' ∈ locations_of_cell c ->
    reaches hp vs l'.

(* Some permutation takes the values of the first exit to those of the
   second. At each location that the first values reach, [lookup] at its
   image in the second heap gives the permuted cell, or nothing if the first
   heap binds nothing there. *)
Definition exits_up_to_locations (vs : list value) (hp : heap)
    (vs' : list value) (hp' : heap) : Prop :=
  ∃ p : permutation,
    vs' = map (permute_value p) vs
    ∧ ∀ l : location,
        reaches hp vs l ->
        lookup (permute p l) hp'
        = option_map (permute_cell p) (lookup l hp).

(* The same of two exit worlds: the same continuation, and values and heaps
   the same up to locations. The static environments and the read records
   are not compared. *)
Definition worlds_up_to_locations (w w' : exit_world) : Prop :=
  exit_cont w = exit_cont w'
  ∧ exits_up_to_locations (exit_values w) (exit_heap w) (exit_values w')
      (exit_heap w').

(* ======================================================================== *)
(* The refinement                                                           *)
(* ======================================================================== *)

(* [FlambdaSemanticsSpec.refines], with two exits compared up to
   locations. *)
Definition refines_up_to_locations : state -> state -> Prop :=
  refines_world worlds_up_to_locations.

(* The same for expressions, from every state whose heap binds every
   location that occurs in the state. *)
Definition expr_refines_up_to_locations (source target : expr) : Prop :=
  ∀ (vars : env) (conts : cont_env) (statics : static_env) (hp : heap)
    (rd : read_record),
    (* CR-someday mshinwell: This premise leaves out runs from a state with a
       location that its heap does not bind. A unit starts from a state
       without one, and a step keeps that (FlambdaLocationsMachineSpec.v). *)
    state_locations_bound (State source vars conts statics hp rd) ->
    refines_up_to_locations (State source vars conts statics hp rd)
      (State target vars conts statics hp rd).

(* ======================================================================== *)
(* The comparison is an equivalence                                         *)
(* ======================================================================== *)

Definition exits_up_to_locations_refl_statement : Prop :=
  ∀ (vs : list value) (hp : heap), exits_up_to_locations vs hp vs hp.

Definition exits_up_to_locations_sym_statement : Prop :=
  ∀ (vs : list value) (hp : heap) (vs' : list value) (hp' : heap),
    exits_up_to_locations vs hp vs' hp' ->
    exits_up_to_locations vs' hp' vs hp.

Definition exits_up_to_locations_trans_statement : Prop :=
  ∀ (vs1 : list value) (hp1 : heap) (vs2 : list value) (hp2 : heap)
    (vs3 : list value) (hp3 : heap),
    exits_up_to_locations vs1 hp1 vs2 hp2 ->
    exits_up_to_locations vs2 hp2 vs3 hp3 ->
    exits_up_to_locations vs1 hp1 vs3 hp3.

(* This is what makes the comparison an equivalence: a permutation that
   relates the two heaps at every location that the values reach maps what
   the values reach onto what the permuted values reach in the second heap. *)
Definition reaches_up_to_locations_statement : Prop :=
  ∀ (p : permutation) (vs : list value) (hp hp' : heap),
    (∀ l : location,
       reaches hp vs l ->
       lookup (permute p l) hp'
       = option_map (permute_cell p) (lookup l hp)) ->
    ∀ l : location,
      reaches hp' (map (permute_value p) vs) (permute p l)
      <-> reaches hp vs l.

(* ======================================================================== *)
(* [refines] implies it, and it is a preorder                               *)
(* ======================================================================== *)

(* Two exits that [refines] takes for the same are the same up to
   locations. *)
Definition same_exit_up_to_locations_statement : Prop :=
  ∀ w w' : exit_world, same_exit w w' -> worlds_up_to_locations w w'.

(* [refines] implies refinement up to locations. *)
Definition refines_up_to_locations_of_refines_statement : Prop :=
  ∀ source target : state,
    refines source target -> refines_up_to_locations source target.

(* The same for expressions. *)
Definition expr_refines_up_to_locations_of_expr_refines_statement : Prop :=
  ∀ source target : expr,
    expr_refines source target ->
    expr_refines_up_to_locations source target.

Definition refines_up_to_locations_refl_statement : Prop :=
  ∀ s : state, refines_up_to_locations s s.

Definition refines_up_to_locations_trans_statement : Prop :=
  ∀ s1 s2 s3 : state,
    refines_up_to_locations s1 s2 ->
    refines_up_to_locations s2 s3 ->
    refines_up_to_locations s1 s3.

Definition expr_refines_up_to_locations_refl_statement : Prop :=
  ∀ e : expr, expr_refines_up_to_locations e e.

Definition expr_refines_up_to_locations_trans_statement : Prop :=
  ∀ e1 e2 e3 : expr,
    expr_refines_up_to_locations e1 e2 ->
    expr_refines_up_to_locations e2 e3 ->
    expr_refines_up_to_locations e1 e3.

(* ======================================================================== *)
(* What it sees and what it does not                                        *)
(* ======================================================================== *)

(* A cell that the values do not reach is not seen: a heap with one more
   entry, at a location that the values do not reach in it, is the same as
   the heap without it. *)
Definition garbage_not_observed_statement : Prop :=
  ∀ (vs : list value) (hp : heap) (l : location) (c : cell),
    ~ reaches ((l, c) :: hp) vs l ->
    exits_up_to_locations vs ((l, c) :: hp) vs hp.

(* Which location a cell is at is not seen: an exit is the same as the
   exit renamed by a permutation. *)
Definition location_names_not_observed_statement : Prop :=
  ∀ (p : permutation) (vs : list value) (hp : heap),
    exits_up_to_locations vs hp (map (permute_value p) vs)
      (permute_heap p hp).

(* A cell that only a symbol reaches is not seen: two exits with the same
   symbol as their value are the same, whatever their heaps. *)
Definition behind_a_symbol_not_observed_statement : Prop :=
  ∀ (s : symbol) (hp hp' : heap),
    exits_up_to_locations [Value_symbol s] hp [Value_symbol s] hp'.

(* Whether two locations are one is seen: two distinct locations bound to
   equal cells are told apart from one location given twice. *)
Definition aliasing_observed_statement : Prop :=
  ∀ (l1 l2 l : location) (c : cell),
    l1 <> l2 ->
    ~ exits_up_to_locations [Value_location l1; Value_location l2]
        [(l1, c); (l2, c)] [Value_location l; Value_location l] [(l, c)].

(* What a cell that is reached holds is seen: a cell that holds no location
   is told apart from every other cell. *)
Definition contents_observed_statement : Prop :=
  ∀ (l l' : location) (c c' : cell),
    locations_of_cell c = [] ->
    c <> c' ->
    ~ exits_up_to_locations [Value_location l] [(l, c)] [Value_location l']
        [(l', c')].
