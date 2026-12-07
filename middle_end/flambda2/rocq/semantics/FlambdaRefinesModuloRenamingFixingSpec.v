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

   [exits_modulo_renaming] compares two exits up to any permutation of
   locations. Here the permutation must move none of the locations of a
   given list. For two expressions the list is that of the locations that
   the state at the start holds; the two runs may still write to the cells
   at those locations. The file has:
   - the comparison [exits_modulo_renaming_fixing], which is reflexive,
     symmetric and transitive at every list, and is [exits_modulo_renaming]
     at the empty list;
   - the refinement of two states at it, which implies
     [refines_modulo_renaming], and two states for which the converse does
     not hold;
   - the refinement of two expressions at it, which holds exactly when
     [expr_refines_modulo_renaming] does.

   The README.md of middle_end/flambda2/rocq/ explains the terms exit and
   refinement. The proofs are in FlambdaRefinesModuloRenamingFixingProofs.v.
*)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlOption OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaContainerTypesSpec
  FlambdaValueSpec FlambdaSemanticsSpec FlambdaHeapSpec FlambdaNominalSpec
  FlambdaNameAbstractionSpec FlambdaLocationsSpec
  FlambdaLocationsMachineSpec FlambdaExitWorldSpec
  FlambdaRefinesModuloRenamingSpec FlambdaRefinesModuloSpec.
Import ListNotations.

(* ======================================================================== *)
(* The comparison                                                           *)
(* ======================================================================== *)

(* This is [exits_modulo_renaming] with one more condition: the permutation
   [p] moves no location of [ls]. The heaps are compared by [lookup], so an
   entry that a later write hides is not compared. *)
Definition exits_modulo_renaming_fixing (ls : list location)
    (vs : list value) (hp : heap) (vs' : list value) (hp' : heap) : Prop :=
  ∃ p : permutation,
    fixes p ls
    ∧ vs' = map (permute_value p) vs
    ∧ ∀ l : location,
        lookup (permute p l) hp'
        = option_map (permute_cell p) (lookup l hp).

(* At the empty list the comparison is [exits_modulo_renaming]. *)
Definition exits_modulo_renaming_fixing_nil_statement : Prop :=
  ∀ (vs : list value) (hp : heap) (vs' : list value) (hp' : heap),
    exits_modulo_renaming_fixing [] vs hp vs' hp'
    <-> exits_modulo_renaming vs hp vs' hp'.

(* At every list the comparison is reflexive, symmetric and transitive. *)
Definition exits_modulo_renaming_fixing_equivalence_statement : Prop :=
  ∀ ls : list location,
    comparison_reflexive (exits_modulo_renaming_fixing ls)
    ∧ comparison_symmetric (exits_modulo_renaming_fixing ls)
    ∧ comparison_transitive (exits_modulo_renaming_fixing ls).

(* ======================================================================== *)
(* Two states                                                               *)
(* ======================================================================== *)

(* The target refines the source modulo a renaming of locations that
   fixes [ls]: [refines_modulo] at the comparison above. The static
   environments and the read records of the two exits are not compared. *)
Definition refines_modulo_renaming_fixing (ls : list location)
    : state -> state -> Prop :=
  refines_modulo (exits_modulo_renaming_fixing ls).

(* Where the target refines the source modulo a renaming that fixes
   [ls], it refines the source modulo a renaming. *)
Definition refines_modulo_renaming_of_fixing_statement : Prop :=
  ∀ (ls : list location) (source target : state),
    refines_modulo_renaming_fixing ls source target ->
    refines_modulo_renaming source target.

(* For two states the converse does not hold, even where each heap binds
   every location that its state holds. In the proof the two heaps bind the
   same two locations to empty blocks of different tags, in opposite order. *)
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

(* The target refines the source modulo a renaming that fixes every location
   of the source state at the start. The target state has the same
   locations, since [locations_of_state] takes none from the expression. *)
Definition expr_refines_modulo_renaming_fixing (source target : expr)
    : Prop :=
  ∀ (vars : env) (conts : cont_env) (statics : static_env) (hp : heap)
    (rd : read_record),
    state_locations_bound (State source vars conts statics hp rd) ->
    refines_modulo_renaming_fixing
      (locations_of_state (State source vars conts statics hp rd))
      (State source vars conts statics hp rd)
      (State target vars conts statics hp rd).

(* For two expressions the two refinements are the same. *)
Definition expr_refines_modulo_renaming_fixing_iff_statement : Prop :=
  ∀ source target : expr,
    expr_refines_modulo_renaming source target
    <-> expr_refines_modulo_renaming_fixing source target.
