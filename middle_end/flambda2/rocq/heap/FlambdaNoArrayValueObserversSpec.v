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

(* Laws of what may follow a unit, for the observers that make no array.

   An observer may make an immutable array with the primitive
   [Make_immutable_array] (FlambdaPrimitiveSpec.v), and the relations
   [worlds_observed] and [refines_under_observers] of
   FlambdaObserversSpec.v range over every observer. This file defines
   the observers that make no array, [observer_free_of_arrays], and
   states the following of the relations [worlds_observed_by] and
   [refines_observed_by] at that class:
   - the relations of every observer imply those of the class;
   - six statements of FlambdaObserversSpec.v and
     FlambdaObserversActionsSpec.v that the statements about every
     observer do not give, as they have a relation of observers in a
     premise or on both sides of an equivalence: the way out, the
     composition, the form over worlds, and the three about renaming;
   - refinement under observers of the class, assuming
     [expr_refines_free_of_arrays], when neither the source nor the static
     code contains [Make_immutable_array] and neither the static bindings
     nor the heap holds an array value;
   - which continuation environments have every entry in the class.
   [state_free_of_arrays] and [cont_free_of_arrays] are defined in
   FlambdaNoArrayValueSpec.v. The README.md of middle_end/flambda2/rocq/
   explains the terms observer, way out and refinement.

   This file is to be reviewed: the two definitions and the ten
   statements. The proofs are in FlambdaNoArrayValueObserversProofs.v,
   which needs no review. Nothing here is a premise of another file. *)

From Stdlib Require Import List.
From OxCamlStdlib Require Import OxCamlLogic.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaValueSpec
  FlambdaSemanticsSpec FlambdaNominalSpec FlambdaEquivarianceSpec
  FlambdaBindersSpec FlambdaHeapSpec FlambdaExitWorldSpec FlambdaRunUnderSpec
  FlambdaObserversSpec FlambdaExitWorldActionsSpec FlambdaNoArrayValueSpec.
Import ListNotations.

(* ======================================================================== *)
(* The observers that make no array                                         *)
(* ======================================================================== *)

(* [c] is an observer in which the primitive that makes an array does not
   occur, at any depth. For given value slots this is a class, that is a
   predicate on what a continuation may stand for. *)
Definition observer_free_of_arrays (slots : list value_slot)
    (c : cont_value) : Prop :=
  observer slots c ∧ cont_free_of_arrays c.

(* Every entry of a continuation environment is in the class, including
   those that an earlier entry hides, exactly when every entry is an
   observer and the environment is free of arrays. *)
Definition observers_free_of_arrays_statement : Prop :=
  ∀ (slots : list value_slot) (conts : cont_env),
    Forall (fun kc => observer_free_of_arrays slots (snd kc)) conts
    <-> observers slots conts ∧ conts_free_of_arrays conts.

(* The target must refine the source from every start whose source state
   is free of arrays. A source containing [Make_immutable_array] has no
   such start, so every target refines it in this sense. *)
Definition expr_refines_free_of_arrays (source target : expr) : Prop :=
  ∀ (vars : env) (conts : cont_env) (statics : static_env) (hp : heap)
    (rd : read_record),
    state_free_of_arrays (State source vars conts statics hp rd) ->
    refines (State source vars conts statics hp rd)
      (State target vars conts statics hp rd).

(* ======================================================================== *)
(* The relations of every observer give those of the class                  *)
(* ======================================================================== *)

Definition worlds_observed_gives_free_of_arrays_statement : Prop :=
  ∀ (slots : list value_slot) (w w' : exit_world),
    worlds_observed slots w w' ->
    worlds_observed_by (observer_free_of_arrays slots) w w'.

Definition refines_under_observers_gives_free_of_arrays_statement : Prop :=
  ∀ (slots : list value_slot) (statics : static_env) (hp : heap)
    (rd : read_record)
    (source target : expr),
    refines_under_observers slots statics hp rd source target ->
    refines_observed_by (observer_free_of_arrays slots) statics hp rd source
      target.

(* ======================================================================== *)
(* The statements of FlambdaObserversSpec.v                                 *)
(* ======================================================================== *)

(* FlambdaObserversSpec.worlds_observed_way_out_statement for the class:
   the way out makes no array. *)
Definition worlds_observed_free_of_arrays_way_out_statement : Prop :=
  ∀ (slots : list value_slot) (w w' : exit_world),
    worlds_observed_by (observer_free_of_arrays slots) w w' ->
    exit_cont w = exit_cont w'
    ∧ same_scalars (exit_values w) (exit_values w')
    ∧ map fst (exit_heap w) = map fst (exit_heap w').

(* FlambdaObserversSpec.expr_refines_under_observers_statement for the
   class, with [expr_refines_free_of_arrays] in the place of
   [expr_refines]. *)
Definition expr_refines_free_of_arrays_under_observers_statement : Prop :=
  ∀ (slots : list value_slot) (statics : static_env) (hp : heap)
    (rd : read_record)
    (source target : expr),
    (* CR-someday mshinwell: The premises on the source and the start leave
       out a source that makes an array, a static environment that holds an
       array value or code that makes one, and a heap that holds an array
       value, as [expr_refines_free_of_arrays] is asked only of starts free
       of arrays. *)
    makes_array source = false ->
    code_makes_no_array statics ->
    statics_no_array_value statics ->
    heap_no_array_value hp ->
    expr_refines_free_of_arrays source target ->
    refines_observed_by (observer_free_of_arrays slots) statics hp rd source
      target.

(* FlambdaObserversSpec.refines_under_observers_trans_statement for the
   class. *)
Definition refines_under_observers_free_of_arrays_trans_statement : Prop :=
  ∀ (slots : list value_slot) (statics : static_env) (hp : heap)
    (rd : read_record)
    (e1 e2 e3 : expr),
    refines_observed_by (observer_free_of_arrays slots) statics hp rd e1 e2 ->
    refines_observed_by (observer_free_of_arrays slots) statics hp rd e2 e3 ->
    refines_observed_by (observer_free_of_arrays slots) statics hp rd e1 e3.

(* FlambdaObserversSpec.under_observers_worlds_statement for the class.
   With closed code, refinement under these observers is equivalent to
   [refines_world] for their world relation, from no variable or
   continuation bound. *)
Definition under_observers_free_of_arrays_worlds_statement : Prop :=
  ∀ (slots : list value_slot) (statics : static_env) (hp : heap)
    (rd : read_record)
    (source target : expr),
    code_closed source = true ->
    code_closed target = true ->
    static_code_closed statics ->
    (refines_observed_by (observer_free_of_arrays slots) statics hp rd source
       target
     <-> refines_world (worlds_observed_by (observer_free_of_arrays slots))
           (State source [] [] statics hp rd)
           (State target [] [] statics hp rd)).

(* ======================================================================== *)
(* The statements of FlambdaObserversActionsSpec.v                          *)
(* ======================================================================== *)

(* A renaming neither adds nor removes the primitive
   (FlambdaNoArrayValueSpec.makes_array_renamed_statement), so an
   observer makes no array exactly when its renaming makes none. *)

(* FlambdaObserversActionsSpec.worlds_observed_equivariant_statement for
   the class. *)
Definition worlds_observed_free_of_arrays_equivariant_statement : Prop :=
  ∀ (r : renaming) (slots : list value_slot) (w w' : exit_world),
    worlds_observed_by (observer_free_of_arrays slots)
      (rename_exit_world r w) (rename_exit_world r w')
    <-> worlds_observed_by (observer_free_of_arrays slots) w w'.

(* [refines_world_observed_equivariant_statement] of
   FlambdaObserversActionsSpec.v, for the class. *)
Definition refines_world_observed_free_of_arrays_equivariant_statement : Prop :=
  ∀ (r : renaming) (slots : list value_slot) (source target : state),
    refines_world (worlds_observed_by (observer_free_of_arrays slots))
      (rename_state r source) (rename_state r target)
    <-> refines_world (worlds_observed_by (observer_free_of_arrays slots))
          source target.

(* [refines_under_observers_equivariant_statement] of
   FlambdaObserversActionsSpec.v, for the class. *)
Definition refines_observed_free_of_arrays_equivariant_statement : Prop :=
  ∀ (r : renaming) (slots : list value_slot) (statics : static_env)
    (hp : heap) (rd : read_record) (source target : expr),
    refines_observed_by (observer_free_of_arrays slots)
      (rename_static_env r statics) hp rd (rename_expr r source)
      (rename_expr r target)
    <-> refines_observed_by (observer_free_of_arrays slots) statics hp rd source
          target.
