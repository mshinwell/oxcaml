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


(* The machine and refinement up to locations: a state, and that state
   with its locations renamed on a heap that has cells more, end
   alike. And the first use: a [Let] whose variable is not used and
   whose defining expression at most allocates may go.

   This file is to be reviewed: [state_extends_up_to_locations] and
   the statements.

   FlambdaUpToLocationsSpec.v has the comparison of two exits up to
   locations and the refinement at it. This file says what of the
   machine makes that refinement usable: which two states it relates
   whatever their term.

   THE TWO STATES. The second is the first with its locations renamed
   by a permutation, on a heap that binds every location that the
   first heap, renamed, binds, to the same cell; it may bind more
   ([state_extends_up_to_locations], by
   FlambdaHeapExtendsSpec.state_extends). The first state must hold
   no location that its heap does not bind
   (FlambdaLocationsMachineSpec.state_locations_bound). Then each of
   the two refines the other up to locations
   ([cells_more_statement]). Two cases of it: a state and the state
   renamed ([permuted_refines_up_to_locations_statement]), and a state
   and the same state on a heap with cells more
   ([garbage_refines_up_to_locations_statement]).

   WHAT A STATE HOLDS, AND WHAT IT REACHES. The locations that a state
   holds are those of FlambdaLocationsSpec.locations_of_state: in the
   values of its variables, in what its continuations stand for, in
   its static environment, in every entry of its heap, an entry that
   a later write hides among them, and in its read record. So the
   cells that the two states must have alike are all those that the
   first heap binds, the cells that are reached only through a symbol
   among them: a state reaches through a symbol, because a step that
   follows may read through it. An exit does not
   (FlambdaUpToLocationsSpec.reaches follows no symbol), because
   nothing follows it in the run, and because the static environments
   of two runs that are compared are not the same. The two read
   records are the same up to the permutation, and their locations
   are bound; no step reads or changes the record
   (FlambdaSemanticsLawsSpec.step_keeps_reads_statement), and an exit is
   not compared by it.

   THE PREMISE. It is the one premise, and it is of the first state
   alone: the second heap may bind a cell that holds a location that
   it does not bind. The state from which a unit starts has it
   (FlambdaLocationsMachineSpec.no_location_bound_statement), and a
   step keeps it ([step_keeps_locations_bound_statement] there). It
   is needed ([unbound_location_observed_statement]): from a state
   that holds a location that its heap does not bind, an allocation
   may bind that very location.

   THE FIRST USE ([unused_let_up_to_locations_statement]). The test is
   that of Simplify where it deletes a [Let] whose variable is not
   used (FlambdaHeapLawsSpec.named_at_most_generative_effects). It lets
   through an allocation of a cell, which
   FlambdaNominalSpec.unused_let_statement does not: the cell is
   garbage from its first step on, and [FlambdaSemanticsSpec.refines]
   sees it ([unused_allocation_not_refines_statement]).

   What is not here. The relation under a context
   (FlambdaContextSpec.plug), and a form of it for two terms that are
   run from two environments. Any statement of a whole unit: see
   FlambdaUpToLocationsSpec.v.

   The proofs are in FlambdaUpToLocationsMachineProofs.v, which needs
   no review. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlOption OxCamlList.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaMapSpec
  FlambdaPrimitiveModel FlambdaValueSpec FlambdaSemanticsSpec
  FlambdaHeapSpec FlambdaNominalSpec FlambdaNameAbstractionSpec
  FlambdaLocationsSpec FlambdaLocationsPrimitiveSpec
  FlambdaLocationsMachineSpec FlambdaExitWorldSpec FlambdaHeapExtendsSpec
  FlambdaUpToLocationsSpec.
From OxCamlFlambda2 Require Import FlambdaHeapLawsSpec.
Import ListNotations.

(* ======================================================================== *)
(* Two states that end alike                                                *)
(* ======================================================================== *)

(* The second state is the first with its locations renamed by a
   permutation, on a heap that may have cells more. *)
Definition state_extends_up_to_locations (s s' : state) : Prop :=
  ∃ p : permutation, state_extends (permute_state p s) s'.

(* The machine respects the comparison: where the first state holds no
   location that its heap does not bind, each of the two refines the
   other up to locations. *)
Definition cells_more_statement : Prop :=
  ∀ s s' : state,
    state_locations_bound s ->
    state_extends_up_to_locations s s' ->
    refines_up_to_locations s s' ∧ refines_up_to_locations s' s.

(* A state and the state renamed. *)
Definition permuted_refines_up_to_locations_statement : Prop :=
  ∀ (p : permutation) (s : state),
    state_locations_bound s ->
    refines_up_to_locations s (permute_state p s)
    ∧ refines_up_to_locations (permute_state p s) s.

(* A state and the same state on a heap that has cells more: cells that
   the state does not hold are garbage from the start. *)
Definition garbage_refines_up_to_locations_statement : Prop :=
  ∀ (e : expr) (vars : env) (conts : cont_env) (statics : static_env)
    (hp hp' : heap) (rd : read_record),
    state_locations_bound (State e vars conts statics hp rd) ->
    heap_extends hp hp' ->
    refines_up_to_locations (State e vars conts statics hp rd)
      (State e vars conts statics hp' rd)
    ∧ refines_up_to_locations (State e vars conts statics hp' rd)
        (State e vars conts statics hp rd).

(* ======================================================================== *)
(* The first use                                                            *)
(* ======================================================================== *)

(* A [Let] whose variable is not used and whose defining expression
   has at most generative effects may go: Simplify's test
   ([Simplify_let_expr], by [Named.at_most_generative_effects]). *)
Definition unused_let_up_to_locations_statement : Prop :=
  ∀ (x : variable) (kind : flambda_kind) (defining_expr : named)
    (body : expr),
    named_at_most_generative_effects defining_expr = true ->
    ~ var_free_in_expr x body ->
    expr_refines_up_to_locations (Let x kind defining_expr body) body.

(* [FlambdaSemanticsSpec.expr_refines] does not hold of them all: it
   sees the cell that an allocation leaves. *)
Definition unused_allocation_not_refines_statement : Prop :=
  ∃ (x : variable) (kind : flambda_kind) (defining_expr : named)
    (body : expr),
    named_at_most_generative_effects defining_expr = true
    ∧ ~ var_free_in_expr x body
    ∧ ~ expr_refines (Let x kind defining_expr body) body.

(* The premise of [expr_refines_up_to_locations] is needed: from some
   state that holds a location that its heap does not bind, the two
   terms above are not related. The witness of the proof: a variable
   holds the location that the allocation takes, and the body exits
   with that variable. *)
Definition unbound_location_observed_statement : Prop :=
  ∃ (x : variable) (kind : flambda_kind) (defining_expr : named)
    (body : expr) (vars : env) (conts : cont_env) (statics : static_env)
    (hp : heap) (rd : read_record),
    named_at_most_generative_effects defining_expr = true
    ∧ ~ var_free_in_expr x body
    ∧ ~ refines_up_to_locations
          (State (Let x kind defining_expr body) vars conts statics hp rd)
          (State body vars conts statics hp rd).
