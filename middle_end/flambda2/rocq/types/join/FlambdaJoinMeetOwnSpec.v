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

(* The model's own meet, where the meet made with the join that checks
   answers.

   This file is to be reviewed: the definitions and the statements.
   The proofs are in FlambdaJoinMeetOwnProofs.v, which needs no review.

   What it is for. FlambdaJoinMeetCheckedSpec.v states the contract of
   a meet, on the runs admitted, of the meet MADE WITH THE JOIN THAT
   CHECKS. That is not the model's own meet, which is made with the
   model's join. Here the two are compared: wherever the meet made
   with the join that checks answers, the model's own meet gives the
   same answer. So what is stated there is true of the model's own
   meet on the inputs on which the meet made with the join that
   checks answers.

   What is stated.
   - The model's join answers the same with a meet that answers more
     ([model_join_monotone_statement]; [join_monotone] and
     [meet_head_le] are of FlambdaMeetTerminationSpec.v, which does
     not state this of the model's join).
   - One join answers less than another ([join_le]): wherever the
     first answers with a meet, the second gives the same answer
     with a meet that answers more. One step of the meet, with a join
     that answers less and a meet of less fuel that answers less,
     answers less ([meet_step_join_le_statement]); so the meet of
     expanded types made with a join that answers less answers less,
     at every fuel ([meet_join_le_statement]). These two are of any
     joins and any choices of the meet. With one join the first is
     [meet_expanded_head_step_monotone_statement] of
     FlambdaMeetTerminationSpec.v, and the second says nothing.
   - The join that checks answers less than the model's join
     ([checked_join_le_model_statement]).
   - So, wherever the meet made with the join that checks answers,
     the model's own meet gives the same answer: with the same test
     for recovering relations, the same choices of the meet, the same
     depth and the same fuels ([own_meet_answers_as_checked_statement]).
     At the fuel of the model it is [model_meet_expanded_head]
     (FlambdaJoinMeet.v) that does ([own_meet_is_model_meet_statement]).
   - So the model's own meet, asked only where the meet made with the
     join that checks answers ([where_answers]), keeps what a meet
     keeps and has the contract of a meet on the runs admitted
     ([own_meet_sound_where_checked_answers_statement]; [run_admitted],
     FlambdaJoinMeetCheckedSpec.v). This one is with the repaired
     test for recovering relations and the choices of the meet that
     are to be proved, as the statement that it is made from.

   What is NOT here.
   - Nothing is said of the model's own meet on an input on which the
     meet made with the join that checks does not answer.
     (FlambdaJoinMeetCheckedSpec.v names two meets in which a join
     fails the check.)
   - "Every join inside the meet passes the check" is said here only
     through the answer of the meet made with the join that checks.
     No statement here names the joins that a meet calls.
   - The meets are those of expanded types. The functions of
     [Flambda2_types] (the meet of types, [add_equation],
     [add_env_extension]) are not compared.
   - As in FlambdaJoinMeetCheckedSpec.v: the model's join is a text of
     the compiler's n-way join, and nothing is said of the compiler's
     meet, nor of the join of the uses of a continuation. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList OxCamlOption.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaMapSpec.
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
   with a meet that answers more. With [join'] the same as [join] it
   is [join_monotone]. *)
Definition join_le (join join' : join_scoped_envs) : Prop :=
  ∀ (mh mh' : meet_expanded_head) (cut_after : Scope.t)
    (initial_env result : Meet_env.t) (initial_tenv : Typing_env.t)
    (scoped_envs : list Typing_env.t),
    meet_head_le mh mh' ->
    join mh cut_after initial_env initial_tenv scoped_envs = Some result ->
    join' mh' cut_after initial_env initial_tenv scoped_envs = Some result.

Definition join_le_same_statement : Prop :=
  ∀ join : join_scoped_envs, join_le join join <-> join_monotone join.

(* One step of the meet. *)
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
    | None => None
    end.

(* The model's own meet, asked only where the meet made with the join
   that checks answers, keeps what a meet keeps, and has the contract
   of a meet on the runs admitted, whatever the depth of the join and
   the fuels. *)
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
