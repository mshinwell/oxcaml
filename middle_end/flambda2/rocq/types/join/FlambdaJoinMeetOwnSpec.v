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

(* Where the checked meet answers, the model's own meet gives the same answer.

   This file is to be reviewed: the definitions and the statements.
   The proofs are in FlambdaJoinMeetOwnProofs.v, which needs no review.

   The model's own meet of expanded types ([model_meet_expanded_head],
   FlambdaJoinMeet.v) is made with the model's join, which transcribes the
   compiler's n-way join. The join that checks ([checked_join_scoped_envs],
   FlambdaJoinMeetChecked.v) answers as the model's join where a check of
   what that join adds passes, and answers nothing elsewhere; the checked
   meet is the meet of expanded types made with it. With the repaired
   choices of the join and of the meet, the checked meet has the contract
   of a meet on the runs admitted ([run_admitted],
   FlambdaJoinMeetCheckedSpec.v).

   A meet answers less than another ([meet_head_le]) when, wherever it
   answers, the other gives the same answer. A join answers less than
   another ([join_le]) when, wherever it answers with a meet, the other
   gives the same answer with any meet that answers more. The statements
   say that the join that checks answers less than the model's join, and
   that a meet made with a join answers less than one made with a join
   that answers more. So, with the repaired choices, the model's own meet,
   asked only where the checked meet answers, has that contract and
   [meet_expanded_head_keeps] (FlambdaMeetSpec.v), which asks among other
   things that the environment answered extends the one given. The
   README.md of middle_end/flambda2/rocq/ explains the term contract. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList OxCamlOption.
From OxCamlFlambda2 Require Import FlambdaTermLanguage
  FlambdaContainerTypesSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar FlambdaTypingEnv
  FlambdaJoinEnv FlambdaMeetGrammar FlambdaExpandHead FlambdaMeetEnv
  FlambdaMeet FlambdaMeetSpec FlambdaMeetExamplesSpec
  FlambdaMeetTerminationSpec FlambdaMeetRunsSpec FlambdaJoinMeet
  FlambdaJoinMeetChecked FlambdaJoinMeetCheckedSpec.
Import ListNotations.

(* ======================================================================== *)
(* The model's join and a meet that answers more                            *)
(* ======================================================================== *)

Definition model_join_monotone_statement : Prop :=
  ∀ (join_choices : Join_env.choices) (join_depth : nat) (fuel : fuels),
    join_monotone (model_join_scoped_envs join_choices join_depth fuel).

(* ======================================================================== *)
(* A join that answers less                                                 *)
(* ======================================================================== *)

(* Wherever [join] answers with a meet, [join'] gives the same answer
   with any meet that answers more. *)
Definition join_le (join join' : join_scoped_envs) : Prop :=
  ∀ (mh mh' : meet_expanded_head) (cut_after : Scope.t)
    (initial_env result : Meet_env.t) (initial_tenv : Typing_env.t)
    (scoped_envs : list Typing_env.t),
    meet_head_le mh mh' ->
    join mh cut_after initial_env initial_tenv scoped_envs = Some result ->
    join' mh' cut_after initial_env initial_tenv scoped_envs = Some result.

Definition join_le_same_statement : Prop :=
  ∀ join : join_scoped_envs, join_le join join <-> join_monotone join.

(* One step of the meet, with [mh] and [mh'] as the meet of less fuel.
   With one join it is [meet_expanded_head_step_monotone_statement]
   (FlambdaMeetTerminationSpec.v). *)
Definition meet_step_join_le_statement : Prop :=
  ∀ (join join' : join_scoped_envs) (choices : meet_choices)
    (mh mh' : meet_expanded_head),
    join_le join join' ->
    meet_head_le mh mh' ->
    meet_head_le (meet_expanded_head_step join choices mh)
      (meet_expanded_head_step join' choices mh').

(* The meet of expanded types, at every fuel. *)
Definition meet_join_le_statement : Prop :=
  ∀ (join join' : join_scoped_envs) (choices : meet_choices) (fuel : nat),
    join_le join join' ->
    meet_head_le (Meet.meet_expanded_head join choices fuel)
      (Meet.meet_expanded_head join' choices fuel).

(* ======================================================================== *)
(* The join that checks and the model's join                                *)
(* ======================================================================== *)

Definition checked_join_le_model_statement : Prop :=
  ∀ (join_choices : Join_env.choices) (join_depth : nat) (fuel : fuels),
    join_le (checked_join_scoped_envs join_choices join_depth fuel)
      (model_join_scoped_envs join_choices join_depth fuel).

(* ======================================================================== *)
(* The two meets                                                            *)
(* ======================================================================== *)

(* Wherever the meet made with the join that checks answers, the
   model's own meet gives the same answer. *)
Definition own_meet_answers_as_checked_statement : Prop :=
  ∀ (join_choices : Join_env.choices) (meet_choices : meet_choices)
    (join_depth : nat) (fuel : fuels) (meet_fuel : nat),
    meet_head_le
      (Meet.meet_expanded_head
         (checked_join_scoped_envs join_choices join_depth fuel) meet_choices
         meet_fuel)
      (Meet.meet_expanded_head
         (model_join_scoped_envs join_choices join_depth fuel) meet_choices
         meet_fuel).

(* At the fuel of the model, the second meet above is the model's
   meet of expanded types. *)
Definition own_meet_is_model_meet_statement : Prop :=
  ∀ (join_choices : Join_env.choices) (meet_choices : meet_choices)
    (join_depth : nat) (fuel : fuels),
    Meet.meet_expanded_head
      (model_join_scoped_envs join_choices join_depth fuel) meet_choices
      (fuel_of_meet fuel)
    = model_meet_expanded_head join_choices meet_choices join_depth fuel.

(* A meet, asked only where another answers: it answers nothing where
   [guard] answers nothing, and what [mh] answers elsewhere. *)
Definition where_answers (guard mh : meet_expanded_head)
    : meet_expanded_head :=
  fun menv expanded1 expanded2 =>
    match guard menv expanded1 expanded2 with
    | Some _ => mh menv expanded1 expanded2
    (* CR-someday mshinwell: Where [guard] does not answer, this arm answers
       nothing, so a statement about [where_answers guard mh] leaves out
       those inputs of [mh]. With the checked meet as [guard], they include
       the two meets of FlambdaJoinMeetCarriedSpec.v. *)
    | None => None
    end.

(* The model's own meet, asked only where the checked meet answers, has
   [meet_expanded_head_keeps] and the contract of a meet on the runs
   admitted, with the repaired choices, at every depth and fuel. *)
Definition own_meet_sound_where_checked_answers_statement : Prop :=
  ∀ (join_depth : nat) (fuel : fuels) (meet_fuel : nat),
    let checked :=
      Meet.meet_expanded_head
        (checked_join_scoped_envs Join_env.repaired_choices join_depth fuel)
        repaired_choices meet_fuel
    in
    let own :=
      Meet.meet_expanded_head
        (model_join_scoped_envs Join_env.repaired_choices join_depth fuel)
        repaired_choices meet_fuel
    in
    meet_expanded_head_keeps (where_answers checked own)
    ∧ meet_expanded_head_sound_on run_admitted (where_answers checked own).
