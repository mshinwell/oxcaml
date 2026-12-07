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

(* This file states what holds no array value in the prototype heap machine.

   The prototype is [heap_step] (FlambdaHeapMachineSpec.v), a machine of its
   own that runs the primitives of the heap and whose exit carries an
   [outcome]: the values, the static environment and the heap. An array
   value is a [Value_immutable_array], which only the primitive
   [Make_immutable_array] makes. A state is free of arrays
   ([state_free_of_arrays], FlambdaNoArrayValueSpec.v) when nothing it holds
   has an array value in it and [Make_immutable_array] occurs nowhere in
   its expression, saved handlers or statically bound code. The file
   defines and states:
   - [heap_state_free_of_arrays] and [outcome_no_array_value]: a state free
     of arrays, and an outcome that holds no array value;
   - a step and a run keep a state free of arrays, and what it exits with
     holds no array value; renaming a state does not change whether it is
     free of arrays, as FlambdaNoArrayValueSpec.v states for [step];
   - [heap_expr_refines_free_of_arrays], the refinement of the prototype
     restricted to source states free of arrays, which commutes with
     renaming, and under which some unused [Let] cannot be removed;
   - two outcomes that hold no array value are related at exit
     ([outcome_related]) exactly when a correspondence between their
     locations and values that relates only values holding none relates
     them.
   The README.md of middle_end/flambda2/rocq/ explains the terms renaming
   and commutes with renaming. Section "FlambdaNoArrayValueSpec.v" of
   heap/README.md gives the account of this file and of that one. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlOption OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaContainerTypesSpec
  FlambdaPrimitive FlambdaSemanticsSpec FlambdaNominalSpec
  FlambdaEquivarianceSpec FlambdaNormaliseSpec FlambdaHeapSpec
  FlambdaHeapMachineSpec FlambdaHeapEquivarianceSpec FlambdaLiftSpec
  FlambdaWellFormedSpec FlambdaMyClosureSpec FlambdaClosuresSpec.
From OxCamlFlambda2 Require Import FlambdaHeapLawsSpec.
From OxCamlFlambda2 Require Import FlambdaNoArrayValueSpec.
Import ListNotations.

(* ======================================================================== *)
(* A state free of arrays                                                   *)
(* ======================================================================== *)

(* A state of the prototype is free of arrays when the state of [step]
   that [forget_heap] gives, with the same heap, is. *)
Definition heap_state_free_of_arrays (s : heap_state) : Prop :=
  state_free_of_arrays (forget_heap s).

(* An outcome holds no array value if its values, static environment and
   heap contain none. *)
Definition outcome_no_array_value (o : outcome) : Prop :=
  (∀ v : value, v ∈ outcome_values o -> no_array_value v = true)
  ∧ statics_no_array_value (outcome_statics o)
  ∧ heap_no_array_value (outcome_heap o).

(* ======================================================================== *)
(* Invariance                                                               *)
(* ======================================================================== *)

(* From a state free of arrays, any next state is free of arrays and any
   exit outcome holds no array value. *)
Definition heap_step_free_of_arrays_statement : Prop :=
  ∀ s : heap_state,
    heap_state_free_of_arrays s ->
    match heap_step s with
    | Heap_step s' => heap_state_free_of_arrays s'
    | Heap_exit _ o => outcome_no_array_value o
    (* CR-someday mshinwell: [heap_step] may be undefined at a state free of
       arrays, and this arm then concludes [True]. *)
    | Heap_undefined => True
    end.

Definition heap_run_free_of_arrays_statement : Prop :=
  ∀ (n : nat) (s : heap_state),
    heap_state_free_of_arrays s ->
    match heap_run n s with
    | Heap_step s' => heap_state_free_of_arrays s'
    | Heap_exit _ o => outcome_no_array_value o
    (* CR-someday mshinwell: [heap_run] may reach an undefined step from a
       state free of arrays, and this arm then concludes [True]. *)
    | Heap_undefined => True
    end.

Definition heap_state_free_of_arrays_renamed_statement : Prop :=
  ∀ (r : renaming) (s : heap_state),
    heap_state_free_of_arrays (rename_heap_state r s)
    <-> heap_state_free_of_arrays s.

(* FlambdaHeapMachineSpec.heap_expr_refines at the closed source states
   that are free of arrays. The target need not be free of arrays, and every
   target refines in this sense a source that makes an array. *)
Definition heap_expr_refines_free_of_arrays (source target : expr) : Prop :=
  ∀ (vars : env) (conts : cont_env) (statics : static_env) (h : heap),
    state_closed (Heap_state source vars conts statics h) ->
    heap_state_free_of_arrays (Heap_state source vars conts statics h) ->
    heap_refines (Heap_state source vars conts statics h)
      (Heap_state target vars conts statics h).

(* [heap_expr_refines_free_of_arrays] commutes with renaming, as
   [heap_expr_refines] does (FlambdaHeapEquivarianceSpec.v). *)
Definition heap_expr_refines_free_of_arrays_equivariant_statement : Prop :=
  ∀ (r : renaming) (source target : expr),
    heap_expr_refines_free_of_arrays source target ->
    heap_expr_refines_free_of_arrays (rename_expr r source)
      (rename_expr r target).

(* FlambdaHeapMachineSpec.delete_write_wrong_statement for the restricted
   refinement: some [Let] of a primitive, whose variable the body does not
   use, cannot be removed, and the state that shows it is free of arrays. *)
Definition delete_write_wrong_free_of_arrays_statement : Prop :=
  ∃ (x : variable) (x_kind : flambda_kind) (p : prim) (args : list simple)
    (body : expr),
    var_free_b x body = false
    ∧ ~ heap_expr_refines_free_of_arrays
          (Let x x_kind (Prim p args) body) body.

(* ======================================================================== *)
(* The relation of the machine with a heap                                  *)
(* ======================================================================== *)

(* Under static environments that hold no array value, if [value_step]
   relates two values that hold none, it relates them with [R] cut down to
   the pairs of values that hold none. *)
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

(* A correspondence whose related values hold no array value. *)
Definition corr_no_array_value (r : correspondence) : Prop :=
  ∀ v v' : value,
    corr_values r v v' ->
    no_array_value v = true ∧ no_array_value v' = true.

(* A correspondence cut down to the pairs of values that hold no array
   value, with the same locations. *)
Definition restrict_to_no_array_value (r : correspondence)
    : correspondence :=
  Correspondence (corr_locations r)
    (fun v v' =>
       corr_values r v v'
       ∧ no_array_value v = true
       ∧ no_array_value v' = true).

(* Under static environments and heaps that hold no array value, a valid
   correspondence stays valid when it is cut down, and on values that hold
   none [value_related] is the same under both. *)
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
   valid correspondence that satisfies [corr_no_array_value] relates their
   values. *)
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
