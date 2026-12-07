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

(* Erasure: the exits of runs with regions kept and with regions dropped.

   This file is to be reviewed: the relation [value_erased] and the two
   statements. The term with its regions dropped is FlambdaRegionsSpec.erase,
   which is reviewed there. This file adds nothing to either machine.
   FlambdaRegionsErasureProofs.v proves the statements.

   The validation is given terms with their regions dropped (decision D37).
   The machine of regions (FlambdaRegionsSpec.v) runs them with their regions
   kept, and may stop for a rule of regions (decisions D45 to D47, and D54 at
   a store). The README.md of middle_end/flambda2/rocq/ explains the terms
   step and exit.

   Both statements are of a run from [initial_region_state]. They assume
   [region_names_fresh]: the symbols of the term and of the static
   environment are below the first symbol that the machine draws, and the
   static environment holds no location. They assume [erasable]: no call
   returns or raises to a handler with a region parameter, no handler states
   anything of a parameter that is a region, and there is no poison constant
   of the kind [Region].

   - [erasure_exits_statement]: if the run on the machine of regions exits,
     the run of the erased term exits through the same continuation, with
     values related by [value_erased_if_usable].
   - [erasure_adds_no_exit_statement]: if the run of the erased term exits,
     the run on the machine of regions exits through the same continuation
     with values so related, or stops with no step.

   [value_erased_if_usable] asks [value_erased] only of a value that may be
   evaluated or is a location. FlambdaRegionsCallsSpec.v states both again
   with [value_erased] of every value at the exit. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlOption OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaContainerTypesSpec
  FlambdaPrimitive FlambdaSemanticsSpec FlambdaClosuresSpec
  FlambdaRegionsSpec.
Import ListNotations.

(* ======================================================================== *)
(* The values                                                               *)
(* ======================================================================== *)

Definition slot_erased (R : value -> value -> Prop)
    (slot slot' : value_slot * value) : Prop :=
  fst slot = fst slot' ∧ R (snd slot) (snd slot').

(* [value_erased rs] compares values recursively, except for the parts of
   partial applications described below. It expands drawn symbols using
   [live_statics rs]. An unbound drawn symbol itself matches no value. *)
#[local] Set Warnings "-register-all".
Inductive value_erased (rs : region_state) : value -> value -> Prop :=
  | Erased_const (c : const) :
    value_erased rs (Value_const c) (Value_const c)
  | Erased_boxed_number (c : const) :
    value_erased rs (Value_boxed_number c) (Value_boxed_number c)
  | Erased_location (l : location) :
    value_erased rs (Value_location l) (Value_location l)
  | Erased_symbol (s : symbol) :
    drawn rs s = false ->
    value_erased rs (Value_symbol s) (Value_symbol s)
  | Erased_block (tag : Z) (fields fields' : list value) :
    Forall2 (value_erased rs) fields fields' ->
    value_erased rs (Value_block tag fields) (Value_block tag fields')
  | Erased_array (elements elements' : list value) :
    Forall2 (value_erased rs) elements elements' ->
    value_erased rs (Value_immutable_array elements)
      (Value_immutable_array elements')
  | Erased_closure (code : code_id)
      (value_slots value_slots' : list (value_slot * value)) :
    Forall2 (slot_erased (value_erased rs)) value_slots value_slots' ->
    value_erased rs (Value_closure code value_slots)
      (Value_closure code value_slots')
  | Erased_closure_of_set (slot : function_slot)
      (function_decls : list (function_slot * code_id))
      (value_slots value_slots' : list (value_slot * value)) :
    Forall2 (slot_erased (value_erased rs)) value_slots value_slots' ->
    value_erased rs (Value_closure_of_set slot function_decls value_slots)
      (Value_closure_of_set slot function_decls value_slots')
  (* The callee and each argument are compared if they may be evaluated or
     are locations. Each argument has the kind of its counterpart, which is
     a constant only where the argument is that constant. *)
  | Erased_partial_application (callee callee' : value)
      (args args' : list value) (args_arity : arity) :
    (value_usable rs callee = true ∨ is_location callee = true ->
     value_erased rs callee callee') ->
    Forall2
      (fun arg arg' =>
         kind_of_value arg' = kind_of_value arg
         ∧ (∀ c : const, arg' = Value_const c -> arg = Value_const c)
         ∧ (value_usable rs arg = true ∨ is_location arg = true ->
            value_erased rs arg arg'))
      args args' ->
    value_erased rs (Value_partial_application callee args args_arity)
      (Value_partial_application callee' args' args_arity)
  | Erased_local_block (s : symbol) (tag : Z) (fields fields' : list value) :
    drawn rs s = true ->
    lookup s (static_values (live_statics rs))
    = Some (Static_block tag fields) ->
    Forall2 (value_erased rs) fields fields' ->
    value_erased rs (Value_symbol s) (Value_block tag fields')
  | Erased_local_boxed_number (s : symbol) (c : const) :
    drawn rs s = true ->
    lookup s (static_values (live_statics rs))
    = Some (Static_boxed_number (Value_const c)) ->
    value_erased rs (Value_symbol s) (Value_boxed_number c)
  | Erased_local_array (s : symbol) (elements elements' : list value) :
    drawn rs s = true ->
    lookup s (static_values (live_statics rs))
    = Some (Static_immutable_array elements) ->
    Forall2 (value_erased rs) elements elements' ->
    value_erased rs (Value_symbol s) (Value_immutable_array elements')
  | Erased_local_closure (s : symbol) (code : code_id)
      (value_slots value_slots' : list (value_slot * value)) :
    drawn rs s = true ->
    lookup s (static_values (live_statics rs))
    = Some (Static_closure code value_slots) ->
    Forall2 (slot_erased (value_erased rs)) value_slots value_slots' ->
    value_erased rs (Value_symbol s) (Value_closure code value_slots')
  | Erased_local_closure_of_set (s : symbol) (slot : function_slot)
      (closure_symbols : list (function_slot * symbol))
      (function_decls : list (function_slot * code_id))
      (value_slots value_slots' : list (value_slot * value)) :
    drawn rs s = true ->
    lookup slot closure_symbols = Some s ->
    map fst closure_symbols = map fst function_decls ->
    static_set_bound (live_statics rs) closure_symbols function_decls
      value_slots ->
    Forall2 (slot_erased (value_erased rs)) value_slots value_slots' ->
    value_erased rs (Value_symbol s)
      (Value_closure_of_set slot function_decls value_slots').

(* The values have one kind, the second is a constant only where the first
   is that constant, and the first is erased to the second if it may be
   evaluated ([value_usable]) or is a location. The part on constants is for
   the check of what a binder states of its value (decision D25). *)
Definition value_erased_if_usable (rs : region_state) (v v' : value)
    : Prop :=
  kind_of_value v' = kind_of_value v
  ∧ (∀ c : const, v' = Value_const c -> v = Value_const c)
  ∧ (value_usable rs v = true ∨ is_location v = true ->
     value_erased rs v v').

(* ======================================================================== *)
(* Statements                                                               *)
(* ======================================================================== *)

(* The state in which the erased term is run: [initial_region_state] with
   the term and the code of the static environment erased. *)
Definition erased_initial_state (e : expr) (statics : static_env) : state :=
  State (erase [] e) [] [] (erase_statics statics) empty_heap no_reads.

(* If the run on the machine of regions exits, the run of the erased term
   exits through the same continuation, with values related to those of the
   first run by [value_erased_if_usable], at the state [rs] of its exit. *)
Definition erasure_exits_statement : Prop :=
  ∀ (e : expr) (statics : static_env) (base : symbol) (fuel : nat)
    (k : continuation) (vs : list value) (rs : region_state),
    region_names_fresh base e statics = true ->
    erasable e statics = true ->
    region_run fuel (initial_region_state e statics base)
    = Region_exit k vs rs ->
    ∃ (vs' : list value) (hp : heap),
      behaves (erased_initial_state e statics) (Exits k vs' hp)
      ∧ Forall2 (value_erased_if_usable rs) vs vs'.

(* If the run of the erased term exits, the run on the machine of regions
   exits through the same continuation, with values related by
   [value_erased_if_usable], or comes to a state with no step. *)
Definition erasure_adds_no_exit_statement : Prop :=
  ∀ (e : expr) (statics : static_env) (base : symbol) (k : continuation)
    (vs' : list value) (hp : heap),
    region_names_fresh base e statics = true ->
    erasable e statics = true ->
    behaves (erased_initial_state e statics) (Exits k vs' hp) ->
    ∃ fuel : nat,
      (∃ fault : region_fault,
        region_run fuel (initial_region_state e statics base)
        = Region_undefined fault)
      ∨ (∃ (vs : list value) (rs : region_state),
          region_run fuel (initial_region_state e statics base)
          = Region_exit k vs rs
          ∧ Forall2 (value_erased_if_usable rs) vs vs').
