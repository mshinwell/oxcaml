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

(* This file defines the step of the machine with the location of an
   allocation given as an argument.

   This file is to be reviewed: [exec_heap_primitive_at] and the five
   definitions after it, and the two statements.

   A step of the machine that allocates computes the location of the new
   cell from the locations that the heap binds
   (FlambdaHeapSpec.fresh_location). [step_at l s] comes to what
   [step s] comes to, but for an allocation, which puts the new cell at
   [l], whether or not the heap already binds [l]. The machine that runs
   is [step]. FlambdaEquivarianceLocationsSpec.v says how [step_at] goes
   through a permutation of locations.

   The two primitives that allocate make a block that has an identity
   and a mutable array (FlambdaHeapSpec.exec_heap_primitive), and a
   [Let] runs them (FlambdaEvalSpec.exec_named). There is one definition
   here for each of the six definitions from [exec_heap_primitive] to
   [step]: it hands [l] on where the term may allocate, and it is the
   definition of the machine in every other case. The two statements say
   that a primitive and a step at the location that [fresh_location]
   gives do what the machine's primitive and step do.

   The proofs are in FlambdaSemanticsStepAtProofs.v, which needs no
   review. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlOption OxCamlList.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaMapSpec
  FlambdaPrimitiveModel FlambdaValueSpec FlambdaPrimitiveSpec FlambdaHeapSpec
  FlambdaSemanticsSpec.
Import ListNotations.

(* ======================================================================== *)
(* The primitives                                                           *)
(* ======================================================================== *)

(* This is FlambdaHeapSpec.exec_heap_primitive with [l] for the location
   of an allocation. The two allocations are those of that function,
   with [l] in the place of [fresh_location h]. A write, and every case
   in which that function has no value, are left to that function. *)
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

(* This is FlambdaHeapSpec.exec_bound_prim with [l] for the location of
   an allocation: a primitive of the heap runs at [l], and every other
   primitive is left to that function. *)
Definition exec_bound_prim_at (l : location) (statics : static_env)
    (h : heap) (p : prim) (vs : list value) : option (value * heap) :=
  match p with
  | Heap p => exec_heap_primitive_at l statics h p vs
  | _ => exec_bound_prim statics h p vs
  end.

(* This is FlambdaHeapSpec.exec_prim with [l] for the location of an
   allocation. The test of the arguments is that of that function. *)
Definition exec_prim_at (l : location) (statics : static_env) (h : heap)
    (p : prim) (vs : list value) : option (value * heap) :=
  if forallb (argument_bound statics h) vs
  then exec_bound_prim_at l statics h p vs
  else None.

(* ======================================================================== *)
(* The step                                                                 *)
(* ======================================================================== *)

(* This is FlambdaEvalSpec.exec_named with [l] for the location of an
   allocation: a primitive runs at [l], and every other defining
   expression is left to that function. *)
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

(* This is FlambdaEvalSpec.rule_let with [l] for the location of an
   allocation. *)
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

(* This is FlambdaSemanticsSpec.step with [l] for the location of an
   allocation: a [Let] runs [rule_let_at], and every other form of term
   is left to [step]. No step of another form allocates. *)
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
