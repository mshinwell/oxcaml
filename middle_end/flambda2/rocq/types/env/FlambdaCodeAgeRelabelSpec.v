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


(* The machines that read the ages of code, under a renaming of symbols
   and code ids.

   The machines are those of FlambdaCodeAgeCallsSpec.v and of
   FlambdaCodeVersionsSpec.v. The file is in this folder because it
   uses the action of a renaming of symbols and code ids
   (FlambdaStaticNamesSpec.static_renaming) on a code age relation
   (FlambdaEnvRelabelSpec.relabel_code_age_relation).
   FlambdaStaticNamesMachineSpec.v states that the step of the machine
   [step], of a state renamed, is the step of the state, renamed.

   What is stated, in this order.
   - A machine given by its step ([run_by machine_step]). Where the
     step of a state renamed is the step of the state, renamed, at
     every state: a run of a state renamed is the run of the state,
     renamed; a state has a behaviour exactly when the state renamed
     has the behaviour renamed; and the target refines the source
     exactly when the target renamed refines the source renamed.
   - A code age relation. The older version that the relation
     relabelled gives a code id relabelled is the older version that
     the relation gives the code id, relabelled, and none where the
     relation gives none. A code id is a second code id or a newer
     version of it, in a relation, exactly when the first relabelled
     is the second relabelled or a newer version of it, in the
     relation relabelled. The test [same_or_newer_b] answers the same
     of the two.
   - [step_aged age_of]. At a direct call whose callee is a closure,
     the machine asks the test whether the code id of the closure is
     the code id named or a newer version of it, in the relation that
     [age_of] gives the static environment. [age_of] respects a
     renaming at a static environment where the test, in the relation
     that [age_of] gives the static environment relabelled, answers at
     two code ids relabelled what the test, in the relation that
     [age_of] gives the static environment, answers at the two. Where
     [age_of] respects the renaming at the static environment of a
     state, the step of the state renamed is the step of the state,
     renamed. Where [age_of] respects the renaming at every static
     environment, the three statements of a machine given by its step
     hold of this machine.
   - The premise on [age_of] cannot be dropped: with an [age_of] that
     gives one relation at every static environment, the step of a
     state is defined and the step of the state renamed is undefined.
   - [step_versions], which is [step_aged code_age_of]. The relation
     [code_age_of] of a static environment relabelled is the relation
     [code_age_of] of the static environment, relabelled. With no
     premise: the step of a state renamed is the step of the state,
     renamed, and the three statements of a machine given by its step
     hold of this machine.
   - [unit_age], the links that the code of a term states: the links
     of a term relabelled are the links of the term, in the same
     order, with both code ids of each link relabelled.
   The proofs are in FlambdaCodeAgeRelabelProofs.v. *)

From Stdlib Require Import PArith ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlOption OxCamlList.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaMapSpec
  FlambdaSemanticsSpec FlambdaNominalSpec FlambdaStaticNamesSpec
  FlambdaCodeAgeCallsSpec FlambdaCodeVersionsSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaCodeAgeRelation FlambdaCodeAgeRelationSpec FlambdaEnvRelabelSpec.
Import ListNotations.

(* ======================================================================== *)
(* A machine given by its step                                              *)
(* ======================================================================== *)

(* Where the step of a state renamed is the step of the state,
   renamed, at every state: a run of at most [fuel] steps of a state
   renamed is the run of at most [fuel] steps of the state, renamed. *)
Definition run_by_relabelled_statement : Prop :=
  ∀ (machine_step : state -> step_result) (r : static_renaming),
    (∀ s : state,
      machine_step (relabel_state r s)
      = relabel_step_result r (machine_step s)) ->
    ∀ (fuel : nat) (s : state),
      run_by machine_step fuel (relabel_state r s)
      = relabel_step_result r (run_by machine_step fuel s).

(* Under the same premise, the state renamed has the behaviour renamed
   on the machine exactly when the state has the behaviour. *)
Definition behaves_by_relabelled_statement : Prop :=
  ∀ (machine_step : state -> step_result) (r : static_renaming),
    (∀ s : state,
      machine_step (relabel_state r s)
      = relabel_step_result r (machine_step s)) ->
    ∀ (s : state) (b : behaviour),
      behaves_by machine_step (relabel_state r s) (relabel_behaviour r b)
      <-> behaves_by machine_step s b.

(* Under the same premise, the target renamed refines the source
   renamed on the machine exactly when the target refines the
   source. *)
Definition refines_by_relabelled_statement : Prop :=
  ∀ (machine_step : state -> step_result) (r : static_renaming),
    (∀ s : state,
      machine_step (relabel_state r s)
      = relabel_step_result r (machine_step s)) ->
    ∀ source target : state,
      refines_by machine_step (relabel_state r source)
        (relabel_state r target)
      <-> refines_by machine_step source target.

(* ======================================================================== *)
(* The test of the ages of code                                             *)
(* ======================================================================== *)

(* The older version that a relation relabelled gives a code id
   relabelled is the older version that the relation gives the code
   id, relabelled; it gives none where the relation gives none. *)
Definition get_older_version_of_relabelled_statement : Prop :=
  ∀ (r : static_renaming) (rel : Code_age_relation.t) (id : code_id),
    Code_age_relation.get_older_version_of (relabel_code_age_relation r rel)
      (relabel_code_id r id)
    = option_map (relabel_code_id r)
        (Code_age_relation.get_older_version_of rel id).

(* The code id [id] relabelled is [id'] relabelled or a newer version
   of it, in the relation relabelled, exactly when [id] is [id'] or a
   newer version of it in the relation. *)
Definition same_or_newer_relabelled_statement : Prop :=
  ∀ (r : static_renaming) (rel : Code_age_relation.t) (id id' : code_id),
    same_or_newer (relabel_code_age_relation r rel) (relabel_code_id r id)
      (relabel_code_id r id')
    <-> same_or_newer rel id id'.

(* The test [same_or_newer_b] answers, of the relation relabelled and
   the two code ids relabelled, what it answers of the relation and
   the two code ids. *)
Definition same_or_newer_b_relabelled_statement : Prop :=
  ∀ (r : static_renaming) (rel : Code_age_relation.t) (id id' : code_id),
    same_or_newer_b (relabel_code_age_relation r rel) (relabel_code_id r id)
      (relabel_code_id r id')
    = same_or_newer_b rel id id'.

(* ======================================================================== *)
(* The machine that is given a code age relation                            *)
(* ======================================================================== *)

(* Where the test, in the relation that [age_of] gives the static
   environment of a state relabelled, answers at every two code ids
   relabelled what the test, in the relation that [age_of] gives the
   static environment of the state, answers at the two: the step of
   the state renamed is the step of the state, renamed. *)
Definition step_aged_relabelled_statement : Prop :=
  ∀ (age_of : static_env -> Code_age_relation.t) (r : static_renaming)
    (s : state),
    (∀ id id' : code_id,
      same_or_newer_b (age_of (relabel_static_env r (state_statics s)))
        (relabel_code_id r id) (relabel_code_id r id')
      = same_or_newer_b (age_of (state_statics s)) id id') ->
    step_aged age_of (relabel_state r s)
    = relabel_step_result r (step_aged age_of s).

(* Where the test answers so at every static environment: a run of at
   most [fuel] steps of a state renamed is the run of at most [fuel]
   steps of the state, renamed. *)
Definition run_aged_relabelled_statement : Prop :=
  ∀ (age_of : static_env -> Code_age_relation.t) (r : static_renaming),
    (∀ (statics : static_env) (id id' : code_id),
      same_or_newer_b (age_of (relabel_static_env r statics))
        (relabel_code_id r id) (relabel_code_id r id')
      = same_or_newer_b (age_of statics) id id') ->
    ∀ (fuel : nat) (s : state),
      run_aged age_of fuel (relabel_state r s)
      = relabel_step_result r (run_aged age_of fuel s).

(* Under the same premise, the state renamed has the behaviour renamed
   on the machine exactly when the state has the behaviour. *)
Definition behaves_aged_relabelled_statement : Prop :=
  ∀ (age_of : static_env -> Code_age_relation.t) (r : static_renaming),
    (∀ (statics : static_env) (id id' : code_id),
      same_or_newer_b (age_of (relabel_static_env r statics))
        (relabel_code_id r id) (relabel_code_id r id')
      = same_or_newer_b (age_of statics) id id') ->
    ∀ (s : state) (b : behaviour),
      behaves_aged age_of (relabel_state r s) (relabel_behaviour r b)
      <-> behaves_aged age_of s b.

(* Under the same premise, the target renamed refines the source
   renamed on the machine exactly when the target refines the
   source. *)
Definition refines_aged_relabelled_statement : Prop :=
  ∀ (age_of : static_env -> Code_age_relation.t) (r : static_renaming),
    (∀ (statics : static_env) (id id' : code_id),
      same_or_newer_b (age_of (relabel_static_env r statics))
        (relabel_code_id r id) (relabel_code_id r id')
      = same_or_newer_b (age_of statics) id id') ->
    ∀ source target : state,
      refines_aged age_of (relabel_state r source) (relabel_state r target)
      <-> refines_aged age_of source target.

(* The premise on [age_of] cannot be dropped. At every static
   environment, [age_of] gives the relation in which the code ids 2
   and 3 each have the older version 1. The state is a direct call
   that names the code id 1, of a closure of the code id 2, with the
   three code ids bound: its step is not [Undefined]. The renaming
   exchanges the code ids 2 and 4 and moves no symbol. In the state
   renamed the closure is of the code id 4, which is not the code id 1
   nor a newer version of it in that relation: the step of the state
   renamed is [Undefined]. *)
Definition step_aged_relabelled_fails_statement : Prop :=
  let age_of := fun _ : static_env => age_example_relation in
  let r := Static_renaming [] [(2%positive, 4%positive)] in
  let s := age_example_state age_example_same_code (Direct 1%positive) in
  step_aged age_of s <> Undefined
  ∧ step_aged age_of (relabel_state r s) = Undefined.

(* ======================================================================== *)
(* The machine given the versions that code states                          *)
(* ======================================================================== *)

(* The relation that the code of a static environment relabelled
   states is the relation that the code of the static environment
   states, relabelled. *)
Definition code_age_of_relabelled_statement : Prop :=
  ∀ (r : static_renaming) (statics : static_env),
    code_age_of (relabel_static_env r statics)
    = relabel_code_age_relation r (code_age_of statics).

(* The step of [step_versions] of a state renamed is the step of the
   state, renamed. *)
Definition step_versions_relabelled_statement : Prop :=
  ∀ (r : static_renaming) (s : state),
    step_versions (relabel_state r s)
    = relabel_step_result r (step_versions s).

(* A run of at most [fuel] steps of that machine, of a state renamed,
   is the run of at most [fuel] steps of the state, renamed. *)
Definition run_versions_relabelled_statement : Prop :=
  ∀ (r : static_renaming) (fuel : nat) (s : state),
    run_aged code_age_of fuel (relabel_state r s)
    = relabel_step_result r (run_aged code_age_of fuel s).

(* The state renamed has the behaviour renamed on that machine exactly
   when the state has the behaviour. *)
Definition behaves_versions_relabelled_statement : Prop :=
  ∀ (r : static_renaming) (s : state) (b : behaviour),
    behaves_aged code_age_of (relabel_state r s) (relabel_behaviour r b)
    <-> behaves_aged code_age_of s b.

(* The target renamed refines the source renamed on that machine
   exactly when the target refines the source. *)
Definition refines_versions_relabelled_statement : Prop :=
  ∀ (r : static_renaming) (source target : state),
    refines_versions (relabel_state r source) (relabel_state r target)
    <-> refines_versions source target.

(* The links that the code of a term relabelled states are the links
   that the code of the term states, in the same order, with both code
   ids of each link relabelled. *)
Definition unit_age_relabelled_statement : Prop :=
  ∀ (r : static_renaming) (e : expr),
    unit_age (relabel_expr r e) = relabel_code_age_relation r (unit_age e).
