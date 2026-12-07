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


(* This file relates states up to location renaming and heap extension.
   Its first use: deleting a [Let] whose variable is not used and whose
   defining expression at most allocates gives a refinement up to locations.

   This file is to be reviewed: [state_extends_up_to_locations] and
   the statements.

   The README.md of middle_end/flambda2/rocq/ explains refinement up to
   locations.

   The refinements here assume [state_locations_bound] of the first state
   (FlambdaLocationsMachineSpec.v): it holds no location that its heap does
   not bind. A unit starts in such a state, and a step keeps the property
   ([no_location_bound_statement] and [step_keeps_locations_bound_statement]
   there).

   The proofs, in FlambdaUpToLocationsMachineProofs.v, need no review. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlOption OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaContainerTypesSpec
  FlambdaPrimitive FlambdaValueSpec FlambdaSemanticsSpec
  FlambdaHeapSpec FlambdaNominalSpec FlambdaNameAbstractionSpec
  FlambdaLocationsSpec FlambdaLocationsPrimitiveSpec
  FlambdaLocationsMachineSpec FlambdaExitWorldSpec FlambdaHeapExtendsSpec
  FlambdaUpToLocationsSpec.
From OxCamlFlambda2 Require Import FlambdaHeapLawsSpec.
Import ListNotations.

(* ======================================================================== *)
(* Two states that end alike                                                *)
(* ======================================================================== *)

(* The second state is the first with its locations permuted, on a heap
   that binds each location bound by the permuted heap as that heap does
   ([state_extends]), even one reached only through a symbol. *)
Definition state_extends_up_to_locations (s s' : state) : Prop :=
  ∃ p : permutation, state_extends (permute_state p s) s'.

(* If the second state extends the first up to locations and the first
   holds no location that its heap does not bind, each of the two refines
   the other up to locations. *)
Definition cells_more_statement : Prop :=
  ∀ s s' : state,
    (* CR-someday mshinwell: This premise leaves out first states that hold a
       location that their heap does not bind, here and in the two statements
       that follow. *)
    state_locations_bound s ->
    state_extends_up_to_locations s s' ->
    refines_up_to_locations s s' ∧ refines_up_to_locations s' s.

(* A state and the same state with its locations permuted each refine the
   other up to locations. *)
Definition permuted_refines_up_to_locations_statement : Prop :=
  ∀ (p : permutation) (s : state),
    state_locations_bound s ->
    refines_up_to_locations s (permute_state p s)
    ∧ refines_up_to_locations (permute_state p s) s.

(* A state and the same state on a heap that extends its heap each refine
   the other up to locations: cells that the state does not hold are
   garbage from the start. *)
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

(* Simplify deletes a [Let] whose variable is not used and whose defining
   expression has at most generative effects (Named.at_most_generative_effects,
   simplify_let_expr.ml). The body refines such a [Let] up to locations. *)
Definition unused_let_up_to_locations_statement : Prop :=
  ∀ (x : variable) (kind : flambda_kind) (defining_expr : named)
    (body : expr),
    named_at_most_generative_effects defining_expr = true ->
    ~ var_free_in_expr x body ->
    expr_refines_up_to_locations (Let x kind defining_expr body) body.

(* Some [Let] whose variable is not used and whose defining expression has
   at most generative effects is not related to its body by
   [expr_refines], which sees the cell that the allocation leaves. *)
Definition unused_allocation_not_refines_statement : Prop :=
  ∃ (x : variable) (kind : flambda_kind) (defining_expr : named)
    (body : expr),
    named_at_most_generative_effects defining_expr = true
    ∧ ~ var_free_in_expr x body
    ∧ ~ expr_refines (Let x kind defining_expr body) body.

(* The bound-location premise is needed for deleting an unused [Let].
   In the counterexample the body exits with a variable whose location
   is bound only in the run that performs the unused allocation. *)
Definition unbound_location_observed_statement : Prop :=
  ∃ (x : variable) (kind : flambda_kind) (defining_expr : named)
    (body : expr) (vars : env) (conts : cont_env) (statics : static_env)
    (hp : heap) (rd : read_record),
    named_at_most_generative_effects defining_expr = true
    ∧ ~ var_free_in_expr x body
    ∧ ~ refines_up_to_locations
          (State (Let x kind defining_expr body) vars conts statics hp rd)
          (State body vars conts statics hp rd).
