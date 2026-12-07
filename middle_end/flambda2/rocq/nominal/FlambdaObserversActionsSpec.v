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

(* How renamings and permutations of locations act on what may follow a unit.

   This file is to be reviewed: the statements. It has no definition.

   The statements concern the following predicates and relations:
   [observer], [observers], [observed_refines], [worlds_observed] and
   [refines_under_observers], and [worlds_observed_by] and
   [refines_observed_by], which take a class of continuation values in the
   place of the observers. The README.md of middle_end/flambda2/rocq/
   explains the terms observer, renaming and world of an exit.

   A renaming is applied jointly to the continuation of an exit, to what
   the continuations stand for, to the code of the static environment and
   to the terms. Each of the definitions above holds exactly when it holds
   of what is renamed. Values and heaps hold no variable or continuation,
   and a renaming renames no symbol, code id or value slot. For a class of
   continuation values, the statements assume that every renaming keeps it.

   A permutation of locations is applied to both sides. A value is a
   constant or a location exactly when the value permuted is, and what the
   way out compares of two worlds is kept.

   Nothing is trusted here. The proofs are in
   FlambdaObserversActionsProofs.v, which needs no review. *)

From Stdlib Require Import ZArith List.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaContainerTypesSpec
  FlambdaValueSpec FlambdaSemanticsSpec FlambdaNominalSpec FlambdaAlphaSpec
  FlambdaEquivarianceSpec FlambdaStaticsInScopeSpec FlambdaHeapSpec
  FlambdaExitWorldSpec FlambdaRunUnderSpec FlambdaObserversSpec
  FlambdaLocationsSpec FlambdaExitWorldActionsSpec.
Import ListNotations.

(* ======================================================================== *)
(* A renaming                                                               *)
(* ======================================================================== *)

(* Under one renaming of both, a result of a step has a behaviour exactly
   when the result renamed has the behaviour renamed. *)
Definition step_result_behaves_equivariant_statement : Prop :=
  ∀ (r : renaming) (result : step_result) (b : behaviour),
    step_result_behaves (rename_result r result) (rename_behaviour r b)
    <-> step_result_behaves result b.

(* [observed_refines] relates two results exactly when it relates the two
   renamed. *)
Definition observed_refines_equivariant_statement : Prop :=
  ∀ (r : renaming) (source target : step_result),
    observed_refines (rename_result r source) (rename_result r target)
    <-> observed_refines source target.

(* A renaming neither adds nor removes a static binding. *)
Definition binds_no_static_equivariant_statement : Prop :=
  ∀ (r : renaming) (e : expr),
    binds_no_static (rename_expr r e) = binds_no_static e.

(* A renaming renames no symbol and no code id, so the static names of a
   term are in scope exactly when those of the term renamed are. *)
Definition expr_statics_in_scope_equivariant_statement : Prop :=
  ∀ (r : renaming) (syms : list symbol) (ids : list code_id) (e : expr),
    expr_statics_in_scope syms ids (rename_expr r e)
    = expr_statics_in_scope syms ids e.

(* A continuation value is an observer exactly when it is one renamed. The
   value slots are not renamed. *)
Definition observer_equivariant_statement : Prop :=
  ∀ (r : renaming) (slots : list value_slot) (c : cont_value),
    observer slots (rename_cont_value r c) <-> observer slots c.

Definition observers_equivariant_statement : Prop :=
  ∀ (r : renaming) (slots : list value_slot) (conts : cont_env),
    observers slots (rename_cont_env r conts) <-> observers slots conts.

(* No observer tells two worlds apart exactly when none tells the two
   renamed apart. *)
Definition worlds_observed_equivariant_statement : Prop :=
  ∀ (r : renaming) (slots : list value_slot) (w w' : exit_world),
    worlds_observed slots (rename_exit_world r w) (rename_exit_world r w')
    <-> worlds_observed slots w w'.

(* [refines_world] with the worlds related by [worlds_observed] holds of
   two states exactly when it holds of the two renamed. *)
Definition refines_world_observed_equivariant_statement : Prop :=
  ∀ (r : renaming) (slots : list value_slot) (source target : state),
    refines_world (worlds_observed slots) (rename_state r source)
      (rename_state r target)
    <-> refines_world (worlds_observed slots) source target.

(* [refines_under_observers] holds of two terms exactly when it holds of
   the two renamed, with the code of the static environment renamed. The
   heap and the read record are not renamed. *)
Definition refines_under_observers_equivariant_statement : Prop :=
  ∀ (r : renaming) (slots : list value_slot) (statics : static_env)
    (hp : heap) (rd : read_record) (source target : expr),
    refines_under_observers slots (rename_static_env r statics) hp rd
      (rename_expr r source) (rename_expr r target)
    <-> refines_under_observers slots statics hp rd source target.

(* ======================================================================== *)
(* A class of what may follow a unit                                        *)
(* ======================================================================== *)

(* The statement assumes that every renaming keeps [O]: what is in it is
   in it renamed. Then [worlds_observed_by O] relates two worlds exactly
   when it relates the two renamed by one renaming. *)
Definition worlds_observed_by_equivariant_statement : Prop :=
  ∀ O : cont_value -> Prop,
    (∀ (r : renaming) (c : cont_value), O c -> O (rename_cont_value r c)) ->
    ∀ (r : renaming) (w w' : exit_world),
      worlds_observed_by O (rename_exit_world r w) (rename_exit_world r w')
      <-> worlds_observed_by O w w'.

(* Under the same assumption on [O], [refines_world] with the worlds
   related by [worlds_observed_by O] holds of two states exactly when it
   holds of the two renamed. *)
Definition refines_world_observed_by_equivariant_statement : Prop :=
  ∀ O : cont_value -> Prop,
    (∀ (r : renaming) (c : cont_value), O c -> O (rename_cont_value r c)) ->
    ∀ (r : renaming) (source target : state),
      refines_world (worlds_observed_by O) (rename_state r source)
        (rename_state r target)
      <-> refines_world (worlds_observed_by O) source target.

(* Under the same assumption on [O], [refines_observed_by O] holds of two
   terms exactly when it holds of the two renamed, with the code of the
   static environment renamed. *)
Definition refines_observed_by_equivariant_statement : Prop :=
  ∀ O : cont_value -> Prop,
    (∀ (r : renaming) (c : cont_value), O c -> O (rename_cont_value r c)) ->
    ∀ (r : renaming) (statics : static_env) (hp : heap) (rd : read_record)
      (source target : expr),
      refines_observed_by O (rename_static_env r statics) hp rd
        (rename_expr r source) (rename_expr r target)
      <-> refines_observed_by O statics hp rd source target.

(* ======================================================================== *)
(* A permutation of locations                                               *)
(* ======================================================================== *)

(* A value is a constant or a location exactly when the value permuted
   is. *)
Definition scalar_permuted_statement : Prop :=
  ∀ (p : permutation) (v : value), scalar (permute_value p v) <-> scalar v.

(* [same_scalars] relates two lists of values exactly when it relates the
   two permuted by one permutation. *)
Definition same_scalars_permuted_statement : Prop :=
  ∀ (p : permutation) (vs vs' : list value),
    same_scalars (map (permute_value p) vs) (map (permute_value p) vs')
    <-> same_scalars vs vs'.

(* After a permutation of a heap, the locations that it binds are those
   that it bound, permuted, in the same order and as many times. *)
Definition heap_domain_permuted_statement : Prop :=
  ∀ (p : permutation) (hp : heap),
    map fst (permute_heap p hp) = map (permute p) (map fst hp).

(* What [worlds_observed_way_out_statement] concludes of two worlds holds
   exactly when it holds of the two permuted by one permutation. *)
(* CR-someday mshinwell: [observed_refines] and [worlds_observed] compare
   locations by equality, and two runs may move the locations that they
   allocate by different permutations. No statement decides whether a
   permutation of locations applied to both sides keeps them. *)
Definition way_out_permuted_statement : Prop :=
  ∀ (p : permutation) (w w' : exit_world),
    (exit_cont (permute_exit_world p w) = exit_cont (permute_exit_world p w')
     ∧ same_scalars (exit_values (permute_exit_world p w))
         (exit_values (permute_exit_world p w'))
     ∧ map fst (exit_heap (permute_exit_world p w))
       = map fst (exit_heap (permute_exit_world p w')))
    <-> (exit_cont w = exit_cont w'
         ∧ same_scalars (exit_values w) (exit_values w')
         ∧ map fst (exit_heap w) = map fst (exit_heap w')).
