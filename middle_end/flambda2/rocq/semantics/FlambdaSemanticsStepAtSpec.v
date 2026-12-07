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

(* This file defines a step of the machine that allocates at a given location.
   The README.md of middle_end/flambda2/rocq/ explains the machine and a step.

   A step of the machine that allocates puts the new cell at the location
   that [fresh_location] computes from the locations that the heap binds.
   [step_at l s] comes to what [step s] comes to, except that an allocation
   puts the new cell at [l], whether or not the heap already binds [l]. The
   machine that runs is [step].

   The two primitives that allocate, [Make_block_with_identity] and
   [Make_mutable_array], are run by [exec_heap_primitive], and a [Let] runs
   them through [exec_named]. Each of the six definitions here, from
   [exec_heap_primitive_at] to [step_at], follows one of the six from
   [exec_heap_primitive] to [step]: it hands [l] on where the term may
   allocate, and is the machine's definition in every other case. The two
   statements say that a primitive and a step at the location that
   [fresh_location] gives do what the machine's primitive and step do.

   FlambdaEquivarianceLocationsSpec.v states how [step_at] commutes with a
   permutation of locations. The proofs are in
   FlambdaSemanticsStepAtProofs.v. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlOption OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaContainerTypesSpec
  FlambdaPrimitive FlambdaValueSpec FlambdaPrimitiveSpec FlambdaHeapSpec
  FlambdaSemanticsSpec.
Import ListNotations.

(* ======================================================================== *)
(* The primitives                                                           *)
(* ======================================================================== *)

(* This is [exec_heap_primitive] with [l] in the place of
   [fresh_location h] in its two allocations. Every other pattern is left
   to [exec_heap_primitive]. *)
Definition exec_heap_primitive_at (l : location) (statics : static_env)
    (h : heap) (p : heap_primitive) (vs : list value)
    : option (value * heap) :=
  match p, vs with
  | Make_block_with_identity mut tag, vs =>
    if forallb (fun v => kind_eqb (kind_of_value v) Value) vs
    then Some (Value_location l, (l, Cell_block mut tag vs) :: h)
    else None
  | Make_mutable_array kind, _ :: _ =>
    let* elements := array_made kind vs in
    Some (Value_location l, (l, Cell_array kind elements) :: h)
  | _, _ => exec_heap_primitive statics h p vs
  end.

(* This is [exec_bound_prim] with [l] for the location of an allocation:
   a primitive of the heap runs at [l], and every other primitive is left
   to [exec_bound_prim]. *)
Definition exec_bound_prim_at (l : location) (statics : static_env)
    (h : heap) (p : prim) (vs : list value) : option (value * heap) :=
  match p with
  | Heap p => exec_heap_primitive_at l statics h p vs
  | _ => exec_bound_prim statics h p vs
  end.

(* This is [exec_prim] with [l] for the location of an allocation, with
   the same test of the arguments. *)
Definition exec_prim_at (l : location) (statics : static_env) (h : heap)
    (p : prim) (vs : list value) : option (value * heap) :=
  if forallb (argument_bound statics h) vs
  then exec_bound_prim_at l statics h p vs
  else None.

(* ======================================================================== *)
(* The step                                                                 *)
(* ======================================================================== *)

(* This is [exec_named] with [l] for the location of an allocation: a
   primitive runs at [l], and every other defining expression is left to
   [exec_named]. *)
Definition exec_named_at (l : location) (statics : static_env) (hp : heap)
    (rd : read_record) (vars : env) (defining_expr : named)
    : option (value * heap * read_record) :=
  match defining_expr with
  | Prim p args =>
    let* vs := eval_simples vars args in
    let* '(v, hp') := exec_prim_at l statics hp p vs in
    Some (v, hp', rd)
  | _ => exec_named statics hp rd vars defining_expr
  end.

(* This is [rule_let] with [l] for the location of an allocation. *)
Definition rule_let_at (l : location) (x : variable) (kind : flambda_kind)
    (defining_expr : named) (body : expr) (vars : env) (conts : cont_env)
    (statics : static_env) (hp : heap) (rd : read_record) : step_result :=
  match exec_named_at l statics hp rd vars defining_expr with
  | Some (v, hp', rd') =>
    if kind_eqb (kind_of_value v) kind
    then Step (State body ((x, v) :: vars) conts statics hp' rd')
    else Undefined
  | None => Undefined
  end.

(* This is [step] with [l] for the location of an allocation: a [Let]
   runs [rule_let_at], and every other form of term is left to [step]. No
   step of another form allocates. *)
Definition step_at (l : location) (s : state) : step_result :=
  match s with
  | State (Let x kind defining_expr body) vars conts statics hp rd =>
    rule_let_at l x kind defining_expr body vars conts statics hp rd
  | _ => step s
  end.

(* ======================================================================== *)
(* At the location that the heap gives                                      *)
(* ======================================================================== *)

(* What a primitive does is what it does at the location that
   [fresh_location] gives for the heap: the same value and the same
   heap, or no value in both. *)
Definition exec_prim_at_fresh_statement : Prop :=
  ∀ (statics : static_env) (h : heap) (p : prim) (vs : list value),
    exec_prim statics h p vs = exec_prim_at (fresh_location h) statics h p vs.

(* What a step comes to is what the step comes to at the location that
   [fresh_location] gives for the heap of the state. *)
Definition step_at_fresh_statement : Prop :=
  ∀ s : state, step s = step_at (fresh_location (state_heap s)) s.
