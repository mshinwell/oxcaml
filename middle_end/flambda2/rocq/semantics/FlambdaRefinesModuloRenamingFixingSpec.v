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

(* Refinement modulo a renaming that fixes the locations of the start.

   This file is to be reviewed: [exits_modulo_renaming_fixing],
   [refines_modulo_renaming_fixing],
   [expr_refines_modulo_renaming_fixing], and the statements.

   FlambdaRefinesModuloRenamingSpec.exits_modulo_renaming compares two
   exits up to any permutation of locations. Here the permutation must
   move none of the locations of a given list. For two expressions the
   list is that of the locations that the state at the start holds; the
   two runs may still write to the cells at those locations. In this
   order, the file has:
   - the comparison, which is reflexive, symmetric and transitive at
     every list, and is [exits_modulo_renaming] at the empty list;
   - the refinement of two states at it, which implies
     FlambdaRefinesModuloRenamingSpec.refines_modulo_renaming, and two
     states of which the second refines the first modulo a renaming and
     not modulo a renaming that fixes the locations of the first;
   - the refinement of two expressions, and that it holds exactly when
     FlambdaRefinesModuloRenamingSpec.expr_refines_modulo_renaming does.

   The proofs are in FlambdaRefinesModuloRenamingFixingProofs.v. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlOption OxCamlList.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaMapSpec
  FlambdaValueSpec FlambdaSemanticsSpec FlambdaHeapSpec FlambdaNominalSpec
  FlambdaNameAbstractionSpec FlambdaLocationsSpec
  FlambdaLocationsMachineSpec FlambdaExitWorldSpec
  FlambdaRefinesModuloRenamingSpec FlambdaRefinesModuloSpec.
Import ListNotations.

(* ======================================================================== *)
(* The comparison                                                           *)
(* ======================================================================== *)

(* The values and the heaps of two exits are the same modulo a renaming
   of locations that fixes [ls]. This is
   FlambdaRefinesModuloRenamingSpec.exits_modulo_renaming with one more
   condition on the permutation [p]: it moves no location of the list
   [ls] (FlambdaNameAbstractionSpec.fixes). So one permutation that
   fixes [ls] moves the values of the first exit onto those of the
   second, and for every location [l], either the first heap does not
   bind [l] and the second does not bind [l] moved, or the first heap
   binds [l] to a cell and the second binds [l] moved to that cell
   moved. The heaps are compared by [lookup]: an entry that a later
   write hides is not compared. *)
Definition exits_modulo_renaming_fixing (ls : list location)
    (vs : list value) (hp : heap) (vs' : list value) (hp' : heap) : Prop :=
  ∃ p : permutation,
    fixes p ls
    ∧ vs' = map (permute_value p) vs
    ∧ ∀ l : location,
        lookup (permute p l) hp'
        = option_map (permute_cell p) (lookup l hp).

(* At the empty list the comparison holds exactly when
   [exits_modulo_renaming] does. *)
Definition exits_modulo_renaming_fixing_nil_statement : Prop :=
  ∀ (vs : list value) (hp : heap) (vs' : list value) (hp' : heap),
    exits_modulo_renaming_fixing [] vs hp vs' hp'
    <-> exits_modulo_renaming vs hp vs' hp'.

(* At every list the comparison is reflexive, symmetric and transitive
   (the three properties of FlambdaRefinesModuloSpec.v). *)
Definition exits_modulo_renaming_fixing_equivalence_statement : Prop :=
  ∀ ls : list location,
    comparison_reflexive (exits_modulo_renaming_fixing ls)
    ∧ comparison_symmetric (exits_modulo_renaming_fixing ls)
    ∧ comparison_transitive (exits_modulo_renaming_fixing ls).

(* ======================================================================== *)
(* Two states                                                               *)
(* ======================================================================== *)

(* The target refines the source modulo a renaming of locations that
   fixes [ls]: this is FlambdaRefinesModuloSpec.refines_modulo at the
   comparison above. For every exit of the source, the target exits by
   the same continuation, with values and a heap that are the same
   modulo a renaming that fixes [ls]; the static environments and the
   read records of the two exits are not compared. And where the target
   exits or goes wrong, the source exits or goes wrong. The definition
   asks nothing of the heaps of the two states. *)
Definition refines_modulo_renaming_fixing (ls : list location)
    : state -> state -> Prop :=
  refines_modulo (exits_modulo_renaming_fixing ls).

(* Where the target refines the source modulo a renaming that fixes
   [ls], it refines the source modulo a renaming. *)
Definition refines_modulo_renaming_of_fixing_statement : Prop :=
  ∀ (ls : list location) (source target : state),
    refines_modulo_renaming_fixing ls source target ->
    refines_modulo_renaming source target.

(* For two states the converse does not hold. There are two states
   whose heaps bind every location that they hold
   (FlambdaLocationsMachineSpec.state_locations_bound), such that the
   second refines the first modulo a renaming, and does not refine it
   modulo a renaming that fixes the locations that the first state
   holds. In the proof the two states apply one continuation, which is
   not bound, to no argument, and exit at once. The heap of the first
   binds two locations to two empty blocks of different tags, and the
   heap of the second binds the same two locations to the two blocks
   exchanged. The exchange of the two locations relates the two exits;
   a permutation that fixes the first location does not, because the
   two heaps have blocks of different tags there. *)
Definition refines_modulo_renaming_fixing_stronger_statement : Prop :=
  ∃ source target : state,
    state_locations_bound source
    ∧ state_locations_bound target
    ∧ refines_modulo_renaming source target
    ∧ ~ refines_modulo_renaming_fixing (locations_of_state source) source
          target.

(* ======================================================================== *)
(* Two expressions                                                          *)
(* ======================================================================== *)

(* The target expression refines the source expression modulo a
   renaming that fixes the locations of the start. The two expressions
   are run from the same environments, static environment, heap and
   read record, where the heap binds every location that the state
   holds. The state of the target refines the state of the source
   modulo a renaming that fixes every location that the state of the
   source holds (FlambdaLocationsSpec.locations_of_state; these are the
   locations that the state of the target holds too, because the
   expression of a state holds no location). *)
Definition expr_refines_modulo_renaming_fixing (source target : expr)
    : Prop :=
  ∀ (vars : env) (conts : cont_env) (statics : static_env) (hp : heap)
    (rd : read_record),
    state_locations_bound (State source vars conts statics hp rd) ->
    refines_modulo_renaming_fixing
      (locations_of_state (State source vars conts statics hp rd))
      (State source vars conts statics hp rd)
      (State target vars conts statics hp rd).

(* For two expressions the two refinements are the same: the target
   refines the source modulo a renaming exactly when it refines the
   source modulo a renaming that fixes the locations of the start. Both
   are asked from every start whose heap binds every location that the
   state holds. *)
Definition expr_refines_modulo_renaming_fixing_iff_statement : Prop :=
  ∀ source target : expr,
    expr_refines_modulo_renaming source target
    <-> expr_refines_modulo_renaming_fixing source target.
