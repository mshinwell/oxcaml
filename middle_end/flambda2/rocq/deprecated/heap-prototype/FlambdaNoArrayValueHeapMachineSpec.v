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

(* The statements of FlambdaNoArrayValueSpec.v about the prototype of the
   heap (FlambdaHeapMachineSpec.v), moved here with their text unchanged.
   The README of heap/, section "FlambdaNoArrayValueSpec.v", gives the
   account of them. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlOption OxCamlList.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaMapSpec
  FlambdaPrimitiveModel FlambdaSemanticsSpec FlambdaNominalSpec
  FlambdaEquivarianceSpec FlambdaNormaliseSpec FlambdaHeapSpec
  FlambdaHeapMachineSpec FlambdaHeapEquivarianceSpec FlambdaLiftSpec
  FlambdaWellFormedSpec FlambdaMyClosureSpec FlambdaClosuresSpec.
From OxCamlFlambda2 Require Import FlambdaHeapLawsSpec.
From OxCamlFlambda2 Require Import FlambdaNoArrayValueSpec.
Import ListNotations.

(* ======================================================================== *)
(* A state free of arrays                                                   *)
(* ======================================================================== *)

(* The same of a state of the machine with a heap. *)
Definition heap_state_free_of_arrays (s : heap_state) : Prop :=
  state_free_of_arrays (forget_heap s).

(* What a state of that machine leaves with holds no array value: the
   values, and the memory they point into. *)
Definition outcome_no_array_value (o : outcome) : Prop :=
  (∀ v : value, v ∈ outcome_values o -> no_array_value v = true)
  ∧ statics_no_array_value (outcome_statics o)
  ∧ heap_no_array_value (outcome_heap o).

(* ======================================================================== *)
(* Invariance                                                               *)
(* ======================================================================== *)

(* The same of the machine with a heap. *)
Definition heap_step_free_of_arrays_statement : Prop :=
  ∀ s : heap_state,
    heap_state_free_of_arrays s ->
    match heap_step s with
    | Heap_step s' => heap_state_free_of_arrays s'
    | Heap_exit _ o => outcome_no_array_value o
    | Heap_undefined => True
    end.

Definition heap_run_free_of_arrays_statement : Prop :=
  ∀ (n : nat) (s : heap_state),
    heap_state_free_of_arrays s ->
    match heap_run n s with
    | Heap_step s' => heap_state_free_of_arrays s'
    | Heap_exit _ o => outcome_no_array_value o
    | Heap_undefined => True
    end.

Definition heap_state_free_of_arrays_renamed_statement : Prop :=
  ∀ (r : renaming) (s : heap_state),
    heap_state_free_of_arrays (rename_heap_state r s)
    <-> heap_state_free_of_arrays s.

(* FlambdaHeapMachineSpec.heap_expr_refines restricted to the closed
   whole source states that are free of arrays. The condition is on the
   source expression with its environments and its memory, so it has
   [makes_array source = false] in it: of a source that makes an
   array it holds of no state, so such a source is refined by every
   target in this sense, and that tells nothing. The condition says
   nothing of the target. The refinement is [heap_refines] as this
   tree has it. That, for a source and a target in neither of
   which the primitive that makes an array occurs, this is the
   refinement of expressions that there was before the array value
   is no statement of this file: it rests on the statements of this
   file (a step keeps the condition; of a value that is not an array
   value [array_of] answers as it did; outcomes that hold no array
   value are related among the values that hold none) and on a
   reading of what changed in the rules of the machine, which
   status/P1.md has. *)
Definition heap_expr_refines_free_of_arrays (source target : expr) : Prop :=
  ∀ (vars : env) (conts : cont_env) (statics : static_env) (h : heap),
    state_closed (Heap_state source vars conts statics h) ->
    heap_state_free_of_arrays (Heap_state source vars conts statics h) ->
    heap_refines (Heap_state source vars conts statics h)
      (Heap_state target vars conts statics h).

(* It commutes with renaming, as [heap_expr_refines] does. *)
Definition heap_expr_refines_free_of_arrays_equivariant_statement : Prop :=
  ∀ (r : renaming) (source target : expr),
    heap_expr_refines_free_of_arrays source target ->
    heap_expr_refines_free_of_arrays (rename_expr r source)
      (rename_expr r target).

(* There is a [Let] of a variable that is not used whose removal is no
   refinement, in this restricted sense: the term makes no array, and
   the removal is refuted under a state that is free of arrays.
   FlambdaHeapMachineSpec.delete_write_wrong_statement, which is of
   [heap_expr_refines], does not say so much: its term may make an
   array, and the state that refutes the refinement may hold an array
   value. *)
Definition delete_write_wrong_free_of_arrays_statement : Prop :=
  ∃ (x : variable) (x_kind : flambda_kind) (p : prim) (args : list simple)
    (body : expr),
    var_free_b x body = false
    ∧ ~ heap_expr_refines_free_of_arrays
          (Let x x_kind (Prim p args) body) body.

(* ======================================================================== *)
(* The relation of the machine with a heap                                  *)
(* ======================================================================== *)

(* A rule that relates two values that hold no array value, under
   static environments that hold none, relates them through values
   that hold none: every pair that the rule hands to [R] is such. *)
Definition value_step_no_array_value_statement : Prop :=
  ∀ (poison_refines : bool) (r : correspondence)
    (statics statics' : static_env) (R : value -> value -> Prop)
    (v v' : value),
    statics_no_array_value statics ->
    statics_no_array_value statics' ->
    no_array_value v = true ->
    no_array_value v' = true ->
    value_step poison_refines r statics statics' R v v' ->
    value_step poison_refines r statics statics'
      (fun w w' =>
         R w w' ∧ no_array_value w = true ∧ no_array_value w' = true)
      v v'.

(* A correspondence that relates no value in which there is an array
   value. *)
Definition corr_no_array_value (r : correspondence) : Prop :=
  ∀ v v' : value,
    corr_values r v v' ->
    no_array_value v = true ∧ no_array_value v' = true.

(* A correspondence cut down to the values that hold no array value. *)
Definition restrict_to_no_array_value (r : correspondence)
    : correspondence :=
  Correspondence (corr_locations r)
    (fun v v' =>
       corr_values r v v'
       ∧ no_array_value v = true
       ∧ no_array_value v' = true).

(* Between memories that hold no array value, a valid correspondence
   cut down is valid, and it relates the values that hold none exactly
   as the whole correspondence did. *)
Definition value_related_restricted_statement : Prop :=
  ∀ (poison_refines : bool) (r : correspondence)
    (statics statics' : static_env) (h h' : heap),
    statics_no_array_value statics ->
    statics_no_array_value statics' ->
    heap_no_array_value h ->
    heap_no_array_value h' ->
    correspondence_valid poison_refines r statics statics' h h' ->
    correspondence_valid poison_refines (restrict_to_no_array_value r)
      statics statics' h h'
    ∧ ∀ v v' : value,
        no_array_value v = true ->
        no_array_value v' = true ->
        (value_related poison_refines r statics statics' v v'
         <-> value_related poison_refines (restrict_to_no_array_value r)
               statics statics' v v').

(* So two outcomes that hold no array value are related exactly when a
   correspondence between values that hold none relates them. *)
Definition outcome_related_no_array_value_statement : Prop :=
  ∀ (poison_refines : bool) (o o' : outcome),
    outcome_no_array_value o ->
    outcome_no_array_value o' ->
    (outcome_related poison_refines o o'
     <-> ∃ r : correspondence,
           corr_no_array_value r
           ∧ correspondence_valid poison_refines r (outcome_statics o)
               (outcome_statics o') (outcome_heap o) (outcome_heap o')
           ∧ Forall2
               (value_related poison_refines r (outcome_statics o)
                  (outcome_statics o'))
               (outcome_values o) (outcome_values o')).
