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

(* What may follow a unit, and refinement up to what may follow it.

   This file is to be reviewed: [scalar], [same_scalars],
   [observed_refines], [binds_no_static], [observer], [observers],
   [worlds_observed], [refines_under_observers], [worlds_observed_by],
   [refines_observed_by], and the statements.

   [FlambdaSemanticsSpec.refines] asks of two exits the same values, so
   it cannot state a pass that changes the values a unit exits with,
   such as a lifting that gives a symbol where there was a block or a
   closure (FlambdaLiftSpec.v). Here two exits are compared by what the
   terms run next can tell apart, and two units by
   [refines_world (worlds_observed slots)], each run with no variable
   and no continuation bound. A pass proves [refines_under_observers],
   which says the same where both units and the static environment have
   closed code ([under_observers_worlds_statement]). Whether the verdict
   on such a pass is to mean this is not decided. The README.md of
   middle_end/flambda2/rocq/ explains the terms observer, world of an
   exit and refinement.

   [worlds_observed] and [refines_under_observers] ask something of
   every observer, so a term added to the language, which gives more
   observers, makes them ask more. The last part of the file defines
   them for any class of continuation values, [observer slots] being
   one, and states for every class that [refines_observed_by] is
   transitive and, if the class holds every way out, that its two forms
   agree where the code is closed. Of a class of the old continuation
   values, these say the same after a term is added.

   The proofs are in FlambdaObserversProofs.v, which needs no review. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaContainerTypesSpec
  FlambdaValueSpec FlambdaSemanticsSpec FlambdaBindersSpec
  FlambdaStaticsInScopeSpec FlambdaUnusedSlotsSpec FlambdaUnusedStaticsSpec
  FlambdaExitWorldSpec FlambdaRunUnderSpec.
Import ListNotations.

(* ======================================================================== *)
(* What an exit is compared by                                              *)
(* ======================================================================== *)

(* A constant or a location. *)
Definition scalar (v : value) : Prop :=
  (∃ c : const, v = Value_const c) ∨ (∃ l : location, v = Value_location l).

(* Two lists of values of the same length, with the same value at each
   place where either list holds a constant or a location. *)
Definition same_scalars (vs vs' : list value) : Prop :=
  Forall2 (fun v v' => scalar v ∨ scalar v' -> v = v') vs vs'.

Definition same_scalars_refl_statement : Prop :=
  ∀ vs : list value, same_scalars vs vs.

Definition same_scalars_trans_statement : Prop :=
  ∀ vs vs' vs'' : list value,
    same_scalars vs vs' -> same_scalars vs' vs'' -> same_scalars vs vs''.

(* [refines] of two step results, an exit compared only by its continuation,
   [same_scalars] of its values and the locations its heap binds, in order.
   The target ends only if the source exits or goes wrong. *)
Definition observed_refines (source target : step_result) : Prop :=
  (∀ (k : continuation) (vs : list value) (hp : heap),
    step_result_behaves source (Exits k vs hp) ->
    ∃ (vs' : list value) (hp' : heap),
      step_result_behaves target (Exits k vs' hp')
      ∧ same_scalars vs vs'
      ∧ map fst hp = map fst hp')
  ∧ (∀ b : behaviour,
      b <> Diverges ->
      step_result_behaves target b ->
      step_result_behaves source Goes_wrong
      ∨ ∃ (k : continuation) (vs : list value) (hp : heap),
          step_result_behaves source (Exits k vs hp)).

Definition observed_refines_refl_statement : Prop :=
  ∀ result : step_result, observed_refines result result.

Definition observed_refines_trans_statement : Prop :=
  ∀ r1 r2 r3 : step_result,
    observed_refines r1 r2 -> observed_refines r2 r3 ->
    observed_refines r1 r3.

(* ======================================================================== *)
(* What may follow a unit                                                   *)
(* ======================================================================== *)

(* Whether an expression has no [Let_static], in it or in its handlers,
   whatever the [Let_static] binds. *)
Fixpoint binds_no_static (e : expr) : bool :=
  match e with
  | Let _ _ _ body | Let_set_of_closures _ _ _ body => binds_no_static body
  | Let_static _ _ => false
  | Let_cont_non_recursive _ h body =>
    handler_binds_no_static h && binds_no_static body
  | Let_cont_recursive handlers body =>
    forallb (fun '(_, h) => handler_binds_no_static h) handlers
    && binds_no_static body
  | Apply _ | Apply_cont _ | Switch _ _ | Invalid => true
  end
with handler_binds_no_static (h : continuation_handler) : bool :=
  match h with
  | Handler _ _ body => binds_no_static body
  end.

(* What may follow a unit: a way out, or a handler with no environment of
   its own that has no [Let_static], names no symbol and no code id, and
   projects none of the value slots given. *)
(* CR-someday mshinwell: [observer] names no symbol, so it leaves out a unit
   linked after this one that names the symbols of this one. *)
Definition observer (slots : list value_slot) (c : cont_value) : Prop :=
  match c with
  | Outer _ => True
  | Closure (Handler _ _ body) [] [] [] =>
    binds_no_static body = true
    ∧ expr_statics_in_scope [] [] body = true
    ∧ slots_unused slots body = true
  | _ => False
  end.

(* Every entry is an observer, including those that an earlier entry
   hides. *)
Definition observers (slots : list value_slot) (conts : cont_env) : Prop :=
  Forall (fun kc => observer slots (snd kc)) conts.

(* A handler that declares a code id deleted and makes a closure of it passes
   [expr_statics_in_scope] and [FlambdaBindersSpec.binds_statics] is
   false of
   it, yet it is not free of the code id; [binds_no_static] refuses it. *)
Definition deleted_code_no_observer_statement : Prop :=
  let d : code_id := 1%positive in
  let body :=
    Let_static [Bind_deleted_code d]
      (Let 1%positive Value (Set_of_closures d []) Invalid)
  in
  let c := Closure (Handler [] (make_handler_metadata []) body) [] [] [] in
  expr_statics_in_scope [] [] body = true
  ∧ binds_statics body = false
  ∧ cont_free_of (Dropped [] [d]) c = false
  ∧ binds_no_static body = false.

(* ======================================================================== *)
(* Two exits that no observer tells apart                                   *)
(* ======================================================================== *)

(* The two exits are through the same continuation, and every observer,
   applied to the values, static environment and heap of each, comes to
   results that [observed_refines] relates. *)
(* CR-someday mshinwell: [worlds_observed] does not ask that two exits
   carry the same imported symbol, such as a predefined exception, alone
   or inside a block. *)
Definition worlds_observed (slots : list value_slot) (w w' : exit_world)
    : Prop :=
  exit_cont w = exit_cont w'
  ∧ ∀ c : cont_value,
      observer slots c ->
      observed_refines
        (apply_cont_value c (exit_values w) (exit_statics w) (exit_heap w)
           (exit_reads w))
        (apply_cont_value c (exit_values w') (exit_statics w')
           (exit_heap w') (exit_reads w')).

(* As a way out is an observer, two worlds that [worlds_observed] relates
   have the same constants and locations among their values, and heaps
   that bind the same locations in the same order. *)
Definition worlds_observed_way_out_statement : Prop :=
  ∀ (slots : list value_slot) (w w' : exit_world),
    worlds_observed slots w w' ->
    exit_cont w = exit_cont w'
    ∧ same_scalars (exit_values w) (exit_values w')
    ∧ map fst (exit_heap w) = map fst (exit_heap w').

(* ======================================================================== *)
(* The form in which a pass proves it                                       *)
(* ======================================================================== *)

(* The two units, run from any one continuation environment of
   observers, come to results that [observed_refines] relates. *)
Definition refines_under_observers (slots : list value_slot)
    (statics : static_env) (hp : heap) (rd : read_record)
      (source target : expr) : Prop :=
  ∀ conts : cont_env,
    observers slots conts ->
    observed_refines (Step (State source [] conts statics hp rd))
      (Step (State target [] conts statics hp rd)).

(* Refinement under all environments gives [refines_under_observers]. *)
Definition expr_refines_under_observers_statement : Prop :=
  ∀ (slots : list value_slot) (statics : static_env) (hp : heap)
    (rd : read_record)
    (source target : expr),
    expr_refines source target ->
    refines_under_observers slots statics hp rd source target.

(* [refines_under_observers] is transitive. *)
Definition refines_under_observers_trans_statement : Prop :=
  ∀ (slots : list value_slot) (statics : static_env) (hp : heap)
    (rd : read_record)
    (e1 e2 e3 : expr),
    refines_under_observers slots statics hp rd e1 e2 ->
    refines_under_observers slots statics hp rd e2 e3 ->
    refines_under_observers slots statics hp rd e1 e3.

(* With closed code in both units and the static environment,
   [refines_under_observers] holds exactly when the units, run with no
   continuation bound, are related by [refines_world] at [worlds_observed]. *)
Definition under_observers_worlds_statement : Prop :=
  ∀ (slots : list value_slot) (statics : static_env) (hp : heap)
    (rd : read_record)
    (source target : expr),
    (* CR-someday mshinwell: These premises, and the same three of
       [refines_observed_by_worlds_statement], leave out units and static
       environments whose code is not closed. *)
    code_closed source = true ->
    code_closed target = true ->
    static_code_closed statics ->
    (refines_under_observers slots statics hp rd source target
     <-> refines_world (worlds_observed slots)
           (State source [] [] statics hp rd)
           (State target [] [] statics hp rd)).

(* ======================================================================== *)
(* A class of what may follow a unit                                        *)
(* ======================================================================== *)

(* [worlds_observed] with the observers replaced by a class [O] of
   continuation values. *)
Definition worlds_observed_by (O : cont_value -> Prop) (w w' : exit_world)
    : Prop :=
  exit_cont w = exit_cont w'
  ∧ ∀ c : cont_value,
      O c ->
      observed_refines
        (apply_cont_value c (exit_values w) (exit_statics w) (exit_heap w)
           (exit_reads w))
        (apply_cont_value c (exit_values w') (exit_statics w')
           (exit_heap w') (exit_reads w')).

(* [refines_under_observers] with the observers replaced by a class [O]:
   every entry of the environment is in [O], including those that an
   earlier entry hides. *)
Definition refines_observed_by (O : cont_value -> Prop)
    (statics : static_env) (hp : heap) (rd : read_record)
      (source target : expr) : Prop :=
  ∀ conts : cont_env,
    Forall (fun kc => O (snd kc)) conts ->
    observed_refines (Step (State source [] conts statics hp rd))
      (Step (State target [] conts statics hp rd)).

(* [worlds_observed] is [worlds_observed_by] at the observers. *)
Definition worlds_observed_by_observer_statement : Prop :=
  ∀ slots : list value_slot,
    worlds_observed slots = worlds_observed_by (observer slots).

(* [refines_under_observers] is [refines_observed_by] at the observers. *)
Definition refines_observed_by_observer_statement : Prop :=
  ∀ slots : list value_slot,
    refines_under_observers slots = refines_observed_by (observer slots).

(* Applying one way out to two lists gives results that [observed_refines]
   relates only if [same_scalars] holds of the lists and the two heaps bind
   the same locations in the same order. *)
Definition observed_refines_way_out_statement : Prop :=
  ∀ (k : continuation) (vs vs' : list value)
    (statics statics' : static_env) (hp hp' : heap) (rd rd' : read_record),
    observed_refines (apply_cont_value (Outer k) vs statics hp rd)
      (apply_cont_value (Outer k) vs' statics' hp' rd') ->
    same_scalars vs vs' ∧ map fst hp = map fst hp'.

(* If one state refines another, [observed_refines] relates the two as
   results still to run. *)
Definition refines_gives_observed_refines_statement : Prop :=
  ∀ source target : state,
    refines source target ->
    observed_refines (Step source) (Step target).

(* [refines_under_observers_trans_statement] for every class. *)
Definition refines_observed_by_trans_statement : Prop :=
  ∀ (O : cont_value -> Prop) (statics : static_env) (hp : heap)
    (rd : read_record)
    (e1 e2 e3 : expr),
    refines_observed_by O statics hp rd e1 e2 ->
    refines_observed_by O statics hp rd e2 e3 ->
    refines_observed_by O statics hp rd e1 e3.

(* [under_observers_worlds_statement] for every class that holds every
   way out. That premise is used from the worlds to the environments, as a
   continuation that an environment does not bind stands for a way out. *)
Definition refines_observed_by_worlds_statement : Prop :=
  ∀ (O : cont_value -> Prop) (statics : static_env) (hp : heap)
    (rd : read_record)
    (source target : expr),
    (∀ k : continuation, O (Outer k)) ->
    code_closed source = true ->
    code_closed target = true ->
    static_code_closed statics ->
    (refines_observed_by O statics hp rd source target
     <-> refines_world (worlds_observed_by O)
           (State source [] [] statics hp rd)
           (State target [] [] statics hp rd)).
