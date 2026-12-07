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

(* The step at a given location commutes with the permutations of locations.

   A step that allocates computes its location from the heap
   ([fresh_location]), so [step] does not commute with every permutation by
   an equation. [step_at] is the step with that location given. A thing
   holds a location when the location occurs in it. In the notions of the
   module [Nominal], the file states, in this order:
   - what a step comes to, a behaviour and the world of an exit hold
     locations, and obey the laws [Nominal.nominal];
   - a primitive at a location, and [step_at], commute with every
     permutation, by an equation, from every state;
   - two locations that the state does not hold give the same result with
     the two exchanged; so a property that no permutation changes holds at
     one such location exactly when it holds at every one, and
     [fresh_location] gives such a location from a state whose heap binds
     every location that the state holds;
   - the relation [steps_to] of a state and a result of its step at such a
     location is equivariant, and determinate up to a permutation.

   The README.md of middle_end/flambda2/rocq/ explains the terms step,
   behaviour and world of an exit. The proofs are in
   FlambdaEquivarianceLocationsProofs.v. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlOption OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaContainerTypesSpec
  FlambdaSemanticsSpec FlambdaHeapSpec FlambdaExitWorldSpec
  FlambdaSemanticsStepAtSpec FlambdaNominalSpec FlambdaNameAbstractionSpec
  FlambdaFreshQuantifierSpec FlambdaLocationsSpec
  FlambdaLocationsPrimitiveSpec FlambdaLocationsMachineSpec
  FlambdaExitWorldActionsSpec.
From OxCamlFlambda2 Require Import FlambdaHeapLawsSpec.
Import ListNotations.

(* ======================================================================== *)
(* What a step comes to, and a behaviour, hold locations                    *)
(* ======================================================================== *)

(* These are the locations of what a step comes to: those of the state
   that it steps to, or those of the values, heap and read record of an
   exit. *)
Definition locations_of_result (result : step_result) : list location :=
  match result with
  | Step s => locations_of_state s
  | Exit _ vs hp rd =>
    locations_of_values vs ++ locations_of_heap hp ++ locations_of_reads rd
  | Undefined => []
  end.

(* These are the locations of a behaviour: those of the values and heap of
   an exit. *)
Definition locations_of_behaviour (b : behaviour) : list location :=
  match b with
  | Exits _ vs hp => locations_of_values vs ++ locations_of_heap hp
  | Goes_wrong | Diverges => []
  end.

(* These records make step results and behaviours things that hold
   locations ([Nominal.contains_names]), acted on by [permute_result] and
   [permute_behaviour], with the equality [=]. *)
Definition result_locations : Nominal.contains_names step_result :=
  Nominal.Contains_names permute_result locations_of_result eq.

Definition behaviour_locations : Nominal.contains_names behaviour :=
  Nominal.Contains_names permute_behaviour locations_of_behaviour eq.

(* Both records obey the laws [Nominal.nominal]. *)
Definition result_locations_nominal_statement : Prop :=
  Nominal.nominal result_locations.

Definition behaviour_locations_nominal_statement : Prop :=
  Nominal.nominal behaviour_locations.

(* ======================================================================== *)
(* What a run leaves at an exit holds locations                             *)
(* ======================================================================== *)

(* These are the locations of the world of an exit ([exit_world]): those
   of its values, static environment, heap and read record. *)
Definition locations_of_exit_world (w : exit_world) : list location :=
  locations_of_values (exit_values w)
  ++ locations_of_static_env (exit_statics w)
  ++ locations_of_heap (exit_heap w)
  ++ locations_of_reads (exit_reads w).

(* This record makes a world a thing that holds locations, acted on by
   [permute_exit_world], with the equality [=]. The statement after it says
   that the record obeys the laws [Nominal.nominal]. *)
Definition exit_world_locations : Nominal.contains_names exit_world :=
  Nominal.Contains_names permute_exit_world locations_of_exit_world eq.

Definition exit_world_locations_nominal_statement : Prop :=
  Nominal.nominal exit_world_locations.

(* ======================================================================== *)
(* The step at a location is equivariant                                    *)
(* ======================================================================== *)

(* A primitive at a location commutes with every permutation [p]: run with
   its location, static environment, heap and arguments moved by [p], it
   gives its value and heap moved by [p], or no value if it gave none. This
   includes the two primitives that allocate. *)
Definition exec_prim_at_permuted_statement : Prop :=
  ∀ (p : permutation) (l : location) (statics : static_env) (h : heap)
    (prim : prim) (vs : list value),
    exec_prim_at (permute p l) (permute_static_env p statics)
      (permute_heap p h) prim (map (permute_value p) vs)
    = option_map (permute_value_and_heap p) (exec_prim_at l statics h prim vs).

(* The step at a location commutes with every permutation [p]: at the
   location moved by [p], from the state moved by [p], it comes to what it
   came to before, moved by [p]. *)
Definition step_at_permuted_statement : Prop :=
  ∀ (p : permutation) (l : location) (s : state),
    step_at (permute p l) (permute_state p s) = permute_result p (step_at l s).

(* This is [step_at] as a function of the pair of a location and a
   state. *)
Definition step_at_of_pair (ls : location * state) : step_result :=
  step_at (fst ls) (snd ls).

(* [step_at_permuted_statement] in the notions of [Nominal]: [step_at] is
   an equivariant function ([Nominal.equivariant]) from the pairs of a
   location and a state to what a step comes to. *)
Definition step_at_equivariant_statement : Prop :=
  Nominal.equivariant (Nominal.pair_names Nominal.single_name state_locations)
    result_locations step_at_of_pair.

(* ======================================================================== *)
(* The choice of the location                                               *)
(* ======================================================================== *)

(* The step at one location that the state does not hold is the step at
   another such location, with the two locations exchanged in the whole of
   what the step comes to. *)
Definition step_at_fresh_choice_statement : Prop :=
  ∀ (l l' : location) (s : state),
    among l (locations_of_state s) = false ->
    among l' (locations_of_state s) = false ->
    step_at l' s = permute_result [(l, l')] (step_at l s).

(* No permutation of locations changes whether [Q] holds of what a step
   comes to. *)
Definition kept_by_permutations (Q : step_result -> Prop) : Prop :=
  ∀ (p : permutation) (result : step_result),
    Q (permute_result p result) <-> Q result.

(* For such a property, these are the same: it holds of the step at all but
   finitely many locations ([for_fresh], written И); at every location that
   the state does not hold; at some location that the state does not hold. *)
Definition step_at_any_fresh_statement : Prop :=
  ∀ (Q : step_result -> Prop) (s : state),
    kept_by_permutations Q ->
    ((И l, Q (step_at l s))
     <-> (∀ l : location,
           among l (locations_of_state s) = false -> Q (step_at l s)))
    ∧ ((И l, Q (step_at l s))
       <-> (∃ l : location,
             among l (locations_of_state s) = false ∧ Q (step_at l s))).

(* [fresh_location] of a heap is [fresh_name] of the locations that the
   heap binds. *)
Definition fresh_location_is_fresh_name_statement : Prop :=
  ∀ h : heap, fresh_location h = fresh_name (domain h).

(* If the heap of a state binds every location that the state holds
   ([state_locations_bound]), the state does not hold the location that
   [fresh_location] gives for its heap. *)
Definition fresh_location_fresh_for_state_statement : Prop :=
  ∀ s : state,
    state_locations_bound s ->
    among (fresh_location (state_heap s)) (locations_of_state s) = false.

(* So, from such a state, a property that no permutation of locations
   changes holds of the step of the machine exactly when it holds of the
   step at all but finitely many locations. *)
Definition step_any_fresh_statement : Prop :=
  ∀ (Q : step_result -> Prop) (s : state),
    kept_by_permutations Q ->
    state_locations_bound s ->
    (Q (step s) <-> И l, Q (step_at l s)).

(* ======================================================================== *)
(* The step as a relation                                                   *)
(* ======================================================================== *)

(* The step of the state at some location that the state does not hold
   comes to [result]. *)
Definition steps_to (s : state) (result : step_result) : Prop :=
  ∃ l : location,
    among l (locations_of_state s) = false ∧ step_at l s = result.

(* This is [steps_to] as a predicate of the pair of a state and a
   result. *)
Definition steps_to_of_pair (sr : state * step_result) : Prop :=
  steps_to (fst sr) (snd sr).

(* The relation is equivariant: it holds of a state and a result exactly
   when it holds of the two moved by any permutation. Here [propositions]
   holds no names and compares propositions by logical equivalence. *)
Definition steps_to_equivariant_statement : Prop :=
  Nominal.equivariant (Nominal.pair_names state_locations result_locations)
    propositions steps_to_of_pair.

(* From a state whose heap binds every location that the state holds, the
   relation holds of the state and what the step of the machine comes to. *)
Definition step_steps_to_statement : Prop :=
  ∀ s : state, state_locations_bound s -> steps_to s (step s).

(* The relation is determinate up to a permutation: two results of one
   state are the same but for a permutation that moves no location of the
   state. *)
Definition steps_to_determinate_statement : Prop :=
  ∀ (s : state) (result result' : step_result),
    steps_to s result ->
    steps_to s result' ->
    ∃ p : permutation,
      fixes p (locations_of_state s) ∧ result' = permute_result p result.
