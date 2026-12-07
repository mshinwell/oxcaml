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

(* Refinement modulo a renaming of locations, on every cell of the heap.

   A location is the name of a cell, and an allocation computes it from
   the heap. [refines] asks that the heaps of two exits are equal, so it
   sees which location each cell is at. Here two exits are the same when
   they have the same continuation and one [permutation] of locations
   carries the values of the first onto those of the second, and the
   first heap, as a finite map, onto the second. Every cell that a lookup
   finds is compared, whereas [refines_up_to_locations] compares only the
   cells that the values of the exit reach.

   The file defines the comparison and the refinement and equivalence
   built on it. It states that [refines] implies the refinement modulo a
   renaming, which implies the refinement up to locations; that one
   permutation of two states whose heaps bind every location that they
   hold keeps the refinement modulo a renaming, where it need not keep
   [refines]; and what the comparison sees and does not see. The
   README.md of middle_end/flambda2/rocq/ explains the terms refinement,
   equivalent and up to locations.

   The proofs are in FlambdaRefinesModuloRenamingProofs.v. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlOption OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaContainerTypesSpec
  FlambdaPrimitive FlambdaValueSpec FlambdaSemanticsSpec FlambdaHeapSpec
  FlambdaNominalSpec FlambdaNameAbstractionSpec FlambdaLocationsSpec
  FlambdaLocationsPrimitiveSpec FlambdaLocationsMachineSpec
  FlambdaExitWorldSpec FlambdaUpToLocationsSpec.
From OxCamlFlambda2 Require Import FlambdaHeapLawsSpec.
Import ListNotations.

(* ======================================================================== *)
(* The comparison of two exits, and the relations                           *)
(* ======================================================================== *)

(* The values and the heaps of two exits are the same modulo a renaming
   when, under one permutation [p], the values of the second are those of
   the first moved, and the lookup of [l] moved in the second heap is the
   lookup of [l] in the first with its cell moved, for every location [l].
   An entry that a later write hides is not compared. *)
Definition exits_modulo_renaming (vs : list value) (hp : heap)
    (vs' : list value) (hp' : heap) : Prop :=
  ∃ p : permutation,
    vs' = map (permute_value p) vs
    ∧ ∀ l : location,
        lookup (permute p l) hp'
        = option_map (permute_cell p) (lookup l hp).

(* Two worlds of exits are the same modulo a renaming when they have the
   same continuation and their values and heaps are the same modulo a
   renaming. *)
Definition worlds_modulo_renaming (w w' : exit_world) : Prop :=
  exit_cont w = exit_cont w'
  ∧ exits_modulo_renaming (exit_values w) (exit_heap w) (exit_values w')
      (exit_heap w').

(* This is [refines] with the two exits compared modulo a renaming of
   locations: the second state refines the first. *)
Definition refines_modulo_renaming : state -> state -> Prop :=
  refines_world worlds_modulo_renaming.

(* The second expression refines the first modulo a renaming: run under
   the same environments, heap and read record, wherever the state of the
   first satisfies [state_locations_bound], the second state refines the
   first modulo a renaming. That premise does not look at the term, so it
   is the same for the two states. *)
Definition expr_refines_modulo_renaming (source target : expr) : Prop :=
  ∀ (vars : env) (conts : cont_env) (statics : static_env) (hp : heap)
    (rd : read_record),
    state_locations_bound (State source vars conts statics hp rd) ->
    refines_modulo_renaming (State source vars conts statics hp rd)
      (State target vars conts statics hp rd).

(* This is [equivalent] with the two exits compared modulo a renaming:
   either state goes wrong exactly when the other does, diverges exactly
   when the other does, and each exit of either is matched by an exit of
   the other. *)
Definition equivalent_modulo_renaming (s s' : state) : Prop :=
  (behaves s Goes_wrong <-> behaves s' Goes_wrong)
  ∧ (behaves s Diverges <-> behaves s' Diverges)
  ∧ (∀ w : exit_world,
      exits_world s w ->
      ∃ w' : exit_world, exits_world s' w' ∧ worlds_modulo_renaming w w')
  ∧ (∀ w' : exit_world,
      exits_world s' w' ->
      ∃ w : exit_world, exits_world s w ∧ worlds_modulo_renaming w w').

(* Two expressions are equivalent modulo a renaming: run under the same
   environments, heap and read record, wherever the state of the first
   satisfies [state_locations_bound], the two states are equivalent modulo
   a renaming. *)
Definition expr_equivalent_modulo_renaming (e e' : expr) : Prop :=
  ∀ (vars : env) (conts : cont_env) (statics : static_env) (hp : heap)
    (rd : read_record),
    state_locations_bound (State e vars conts statics hp rd) ->
    equivalent_modulo_renaming (State e vars conts statics hp rd)
      (State e' vars conts statics hp rd).

(* ======================================================================== *)
(* The heap as a finite map                                                 *)
(* ======================================================================== *)

(* Two heaps are the same finite map: every location has the same lookup
   in both. *)
Definition heap_same_map (h h' : heap) : Prop :=
  ∀ l : location, lookup l h = lookup l h'.

(* These are the locations that a lookup finds in a heap: each location
   that the heap binds, and the locations in the cell that [lookup] gives
   for it. No location is followed further. *)
Definition locations_found (h : heap) : list location :=
  flat_map
    (fun l =>
       match lookup l h with
       | Some c => l :: locations_of_cell c
       | None => []
       end)
    (domain h).

(* A heap as a finite map is a thing that holds locations
   ([Nominal.contains_names]): the action is [permute_heap], its locations
   are [locations_found], and its equality is [heap_same_map]. *)
Definition heap_map_locations : Nominal.contains_names heap :=
  Nominal.Contains_names permute_heap locations_found heap_same_map.

(* It obeys the laws [Nominal.nominal]. *)
Definition heap_map_locations_nominal_statement : Prop :=
  Nominal.nominal heap_map_locations.

(* The values and the heaps of two exits are the same modulo a renaming
   exactly when one permutation moves the values of the first onto those
   of the second, and the first heap onto a heap that is the same finite
   map as the second. *)
Definition exits_modulo_renaming_orbit_statement : Prop :=
  ∀ (vs : list value) (hp : heap) (vs' : list value) (hp' : heap),
    exits_modulo_renaming vs hp vs' hp'
    <-> ∃ p : permutation,
          vs' = map (permute_value p) vs
          ∧ heap_same_map hp' (permute_heap p hp).

(* ======================================================================== *)
(* The comparison is an equivalence                                         *)
(* ======================================================================== *)

Definition exits_modulo_renaming_refl_statement : Prop :=
  ∀ (vs : list value) (hp : heap), exits_modulo_renaming vs hp vs hp.

Definition exits_modulo_renaming_sym_statement : Prop :=
  ∀ (vs : list value) (hp : heap) (vs' : list value) (hp' : heap),
    exits_modulo_renaming vs hp vs' hp' ->
    exits_modulo_renaming vs' hp' vs hp.

Definition exits_modulo_renaming_trans_statement : Prop :=
  ∀ (vs1 : list value) (hp1 : heap) (vs2 : list value) (hp2 : heap)
    (vs3 : list value) (hp3 : heap),
    exits_modulo_renaming vs1 hp1 vs2 hp2 ->
    exits_modulo_renaming vs2 hp2 vs3 hp3 ->
    exits_modulo_renaming vs1 hp1 vs3 hp3.

(* ======================================================================== *)
(* Between [refines] and the relation up to locations                       *)
(* ======================================================================== *)

(* Two worlds that [refines] takes for the same ([same_exit]) are the
   same modulo a renaming. *)
Definition same_exit_modulo_renaming_statement : Prop :=
  ∀ w w' : exit_world, same_exit w w' -> worlds_modulo_renaming w w'.

(* So a refinement proved at [refines] holds at this relation, of two
   states and of two expressions. *)
Definition refines_modulo_renaming_of_refines_statement : Prop :=
  ∀ source target : state,
    refines source target -> refines_modulo_renaming source target.

Definition expr_refines_modulo_renaming_of_expr_refines_statement : Prop :=
  ∀ source target : expr,
    expr_refines source target ->
    expr_refines_modulo_renaming source target.

(* Two worlds that are the same modulo a renaming are the same up to
   locations ([worlds_up_to_locations]), which compares only the cells that
   the values of the first exit reach. So a refinement modulo a renaming is
   a refinement up to locations, of two states and of two expressions. *)
Definition worlds_up_to_locations_of_modulo_renaming_statement : Prop :=
  ∀ w w' : exit_world,
    worlds_modulo_renaming w w' -> worlds_up_to_locations w w'.

Definition refines_up_to_locations_of_modulo_renaming_statement : Prop :=
  ∀ source target : state,
    refines_modulo_renaming source target ->
    refines_up_to_locations source target.

Definition expr_refines_up_to_locations_of_modulo_renaming_statement : Prop :=
  ∀ source target : expr,
    expr_refines_modulo_renaming source target ->
    expr_refines_up_to_locations source target.

(* ======================================================================== *)
(* The relation is a preorder                                               *)
(* ======================================================================== *)

Definition refines_modulo_renaming_refl_statement : Prop :=
  ∀ s : state, refines_modulo_renaming s s.

Definition refines_modulo_renaming_trans_statement : Prop :=
  ∀ s1 s2 s3 : state,
    refines_modulo_renaming s1 s2 ->
    refines_modulo_renaming s2 s3 ->
    refines_modulo_renaming s1 s3.

Definition expr_refines_modulo_renaming_refl_statement : Prop :=
  ∀ e : expr, expr_refines_modulo_renaming e e.

Definition expr_refines_modulo_renaming_trans_statement : Prop :=
  ∀ e1 e2 e3 : expr,
    expr_refines_modulo_renaming e1 e2 ->
    expr_refines_modulo_renaming e2 e3 ->
    expr_refines_modulo_renaming e1 e3.

(* ======================================================================== *)
(* A permutation of locations keeps the relation                            *)
(* ======================================================================== *)

(* A state whose heap binds every location that it holds and that state
   with its locations moved by a permutation ([permute_state]) are
   equivalent modulo a renaming. *)
Definition permuted_equivalent_modulo_renaming_statement : Prop :=
  ∀ (p : permutation) (s : state),
    state_locations_bound s ->
    equivalent_modulo_renaming s (permute_state p s).

(* The refinement modulo a renaming is equivariant at states whose heaps
   bind every location that they hold: if the second refines the first,
   the second moved by a permutation refines the first moved by it. The
   next statement says the same of the equivalence. *)
Definition refines_modulo_renaming_equivariant_statement : Prop :=
  ∀ (p : permutation) (source target : state),
    state_locations_bound source ->
    state_locations_bound target ->
    refines_modulo_renaming source target ->
    refines_modulo_renaming (permute_state p source)
      (permute_state p target).

Definition equivalent_modulo_renaming_equivariant_statement : Prop :=
  ∀ (p : permutation) (s s' : state),
    state_locations_bound s ->
    state_locations_bound s' ->
    equivalent_modulo_renaming s s' ->
    equivalent_modulo_renaming (permute_state p s) (permute_state p s').

(* [refines] is not equivariant: for some two states whose heaps bind
   every location that they hold, and some permutation, the second state
   refines the first, and the second moved by the permutation does not
   refine the first moved by it. *)
Definition refines_not_equivariant_statement : Prop :=
  ∃ (p : permutation) (source target : state),
    state_locations_bound source
    ∧ state_locations_bound target
    ∧ refines source target
    ∧ ~ refines (permute_state p source) (permute_state p target).

(* ======================================================================== *)
(* The equivalence                                                          *)
(* ======================================================================== *)

Definition equivalent_modulo_renaming_refl_statement : Prop :=
  ∀ s : state, equivalent_modulo_renaming s s.

Definition equivalent_modulo_renaming_sym_statement : Prop :=
  ∀ s s' : state,
    equivalent_modulo_renaming s s' -> equivalent_modulo_renaming s' s.

Definition equivalent_modulo_renaming_trans_statement : Prop :=
  ∀ s1 s2 s3 : state,
    equivalent_modulo_renaming s1 s2 ->
    equivalent_modulo_renaming s2 s3 ->
    equivalent_modulo_renaming s1 s3.

(* Two states that are [equivalent], and two expressions that are
   [expr_equivalent], are equivalent modulo a renaming. *)
Definition equivalent_modulo_renaming_of_equivalent_statement : Prop :=
  ∀ s s' : state, equivalent s s' -> equivalent_modulo_renaming s s'.

Definition expr_equivalent_modulo_renaming_of_equivalent_statement : Prop :=
  ∀ e e' : expr,
    expr_equivalent e e' -> expr_equivalent_modulo_renaming e e'.

(* Of two states that are equivalent modulo a renaming, each refines the
   other modulo a renaming. *)
Definition equivalent_modulo_renaming_refines_statement : Prop :=
  ∀ s s' : state,
    equivalent_modulo_renaming s s' ->
    refines_modulo_renaming s s' ∧ refines_modulo_renaming s' s.

(* ======================================================================== *)
(* What the comparison sees and what it does not                            *)
(* ======================================================================== *)

(* The comparison does not see which location a cell is at: the values
   and the heap of an exit, and the same moved by a permutation, are the
   same modulo a renaming. *)
Definition location_names_not_seen_statement : Prop :=
  ∀ (p : permutation) (vs : list value) (hp : heap),
    exits_modulo_renaming vs hp (map (permute_value p) vs)
      (permute_heap p hp).

(* The comparison does not see an entry that a later write hides: a heap
   whose first two entries are at one location is the same as the heap
   without the second of them. *)
Definition hidden_entry_not_seen_statement : Prop :=
  ∀ (vs : list value) (hp : heap) (l : location) (c c' : cell),
    exits_modulo_renaming vs ((l, c) :: (l, c') :: hp) vs ((l, c) :: hp).

(* The comparison sees a cell that no value of the exit reaches: two
   exits with no value and one cell each, the first holding no location
   and the second a different cell, are not the same modulo a renaming. *)
Definition unreached_cell_seen_statement : Prop :=
  ∀ (l l' : location) (c c' : cell),
    locations_of_cell c = [] ->
    c <> c' ->
    ~ exits_modulo_renaming [] [(l, c)] [] [(l', c')].

(* The removal of a [Let] that passes Simplify's test is not always a
   refinement modulo a renaming: for some [Let] whose variable is not free
   in its body ([var_free_in_expr]) and whose defining expression has at
   most generative effects ([named_at_most_generative_effects]), the body
   does not refine the [Let] modulo a renaming. In the witness the [Let]
   allocates a block, so it exits with one cell more. *)
Definition unused_allocation_seen_statement : Prop :=
  ∃ (x : variable) (kind : flambda_kind) (defining_expr : named)
    (body : expr),
    named_at_most_generative_effects defining_expr = true
    ∧ ~ var_free_in_expr x body
    ∧ ~ expr_refines_modulo_renaming (Let x kind defining_expr body) body.

(* This defining expression allocates a mutable block of the tag given,
   with no field. *)
Definition empty_mutable_block (tag : Z) : named :=
  Prim (Heap (Make_block_with_identity Cell_mutable tag)) [].

(* This term binds variable 1 to a new block of tag 0 and variable 2 to
   a new block of tag 1, each made by [empty_mutable_block], and applies
   continuation 1 to the two variables, in that order, with no trap
   action. If [tag_0_first] is true it allocates the block of tag 0 first;
   otherwise it allocates the block of tag 1 first. *)
Definition two_blocks (tag_0_first : bool) : expr :=
  let leave :=
    Apply_cont
      (Apply_cont_expr 1%positive [Var 1%positive; Var 2%positive] None)
  in
  if tag_0_first
  then
    Let 1%positive Value (empty_mutable_block 0)
      (Let 2%positive Value (empty_mutable_block 1) leave)
  else
    Let 2%positive Value (empty_mutable_block 1)
      (Let 1%positive Value (empty_mutable_block 0) leave).

(* This state runs a term from the empty heap and the empty read record
   ([no_reads]), with no variable and no continuation bound, under the
   static environment that binds no code and no symbol. *)
Definition from_nothing (e : expr) : state :=
  State e [] [] empty_static_env empty_heap no_reads.

(* The comparison does not see the order of these two allocations: the
   two terms [two_blocks], each run by [from_nothing], are equivalent
   modulo a renaming, and the term that allocates the block of tag 1 first
   does not refine the other at [refines], since the two blocks have
   exchanged their locations. *)
Definition allocations_exchanged_statement : Prop :=
  equivalent_modulo_renaming (from_nothing (two_blocks true))
    (from_nothing (two_blocks false))
  ∧ ~ refines (from_nothing (two_blocks true))
        (from_nothing (two_blocks false)).
