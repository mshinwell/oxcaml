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

(* The contract of the meet of expanded types made with a checked join.

   This file is to be reviewed: the definition of the predicate and
   the statements. The join with the check is in
   FlambdaJoinMeetChecked.v, which is to be reviewed too. The proofs
   are in FlambdaJoinMeetCheckedProofs.v, which needs no review.

   The model's join ([model_join_scoped_envs], FlambdaJoinMeet.v)
   transcribes the compiler's n-way join; the compiler's default is the
   binary join. The join that checks ([checked_join_scoped_envs]) runs
   the model's join and answers nothing unless the last phase of that
   join (a) defines no variable and (b) gives equations only to names
   that have an equation in the level cut from each environment joined.
   It is not a function of the compiler.

   A run is admitted ([run_admitted]) when the blocks that [Simple]s of
   known variables evaluate to have tags in range and the variables that
   may occur in terms have values. The functions of the meet keep this
   predicate. A run has it if its valuation and static environment are
   in range and the valuation agrees with a machine that binds the
   variables that may occur in terms. Where the join that checks
   answers, the model's join answers the same. With the repaired test
   for recovering relations, the join that checks has the contract of a
   join on the admitted runs, and the meet made with it has the contract
   of a meet on those runs, at every fuel.

   The README.md of middle_end/flambda2/rocq/ explains the terms
   contract, valuation and in range. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList OxCamlOption.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaContainerTypesSpec
  FlambdaSemanticsSpec FlambdaClosuresSpec FlambdaRangeSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaBindingTime FlambdaTypingEnv
  FlambdaTypingEnvSpec FlambdaJoinEnv FlambdaJoinSpec FlambdaMeetGrammar
  FlambdaExpandHead FlambdaMeetEnv FlambdaMeet FlambdaMeetSpec
  FlambdaMeetExamplesSpec FlambdaMeetRunsSpec FlambdaJoinMeet
  FlambdaJoinMeetChecked.
Import ListNotations.

(* ======================================================================== *)
(* The predicate on runs                                                    *)
(* ======================================================================== *)

(* A run is admitted when every block that a [Simple] of known variables
   evaluates to, the static block of every symbol included, has its tag in
   range, and every variable that may occur in terms has a value. *)
Definition run_admitted : run_predicate :=
  fun statics valuation tenv =>
    (* CR-someday mshinwell: The contracts of this file leave out runs in
       which a [Simple] of known variables evaluates to a block whose tag
       is out of range. *)
    blocks_have_tags (knows tenv) statics valuation
    (* CR-someday mshinwell: The contracts of this file leave out runs in
       which a variable that may occur in terms has no value. *)
    ∧ bound_in_terms tenv valuation.

(* The five ways in which the functions of the meet make a satisfied
   environment keep the predicate. *)
Definition run_admitted_handed_on_statement : Prop := handed_on run_admitted.

(* A valuation in range, with a static environment in range, that
   agrees with a machine which binds the variables that may occur in
   terms, has the predicate. *)
Definition in_range_run_admitted_statement : Prop :=
  ∀ (tenv : Typing_env.t) (statics : static_env) (valuation vars : env),
    statics_in_range statics ->
    env_in_range valuation ->
    bound_in_terms tenv vars ->
    agrees_in_terms tenv valuation vars ->
    run_admitted statics valuation tenv.

(* ======================================================================== *)
(* The join that checks                                                     *)
(* ======================================================================== *)

(* Where the join that checks answers, the model's join answers the same. *)
Definition checked_join_answers_as_model_statement : Prop :=
  ∀ (join_choices : Join_env.choices) (join_depth : nat) (fuel : fuels)
    (meet_head : meet_expanded_head) (cut_after : Scope.t)
    (menv result : Meet_env.t) (tenv : Typing_env.t)
    (envs : list Typing_env.t),
    checked_join_scoped_envs join_choices join_depth fuel meet_head cut_after
      menv tenv envs
    = Some result ->
    model_join_scoped_envs join_choices join_depth fuel meet_head cut_after
      menv tenv envs
    = Some result.

(* With the repaired test for recovering relations
   ([Join_env.repaired_choices], FlambdaJoinEnv.v), not the compiler's,
   the join that checks has the contract of a join on the admitted runs. *)
Definition checked_join_sound_on_statement : Prop :=
  ∀ (join_depth : nat) (fuel : fuels),
    join_scoped_envs_sound_on run_admitted
      (checked_join_scoped_envs Join_env.repaired_choices join_depth fuel).

(* ======================================================================== *)
(* The meet made with it                                                    *)
(* ======================================================================== *)

(* The meet made with the join that checks and with [repaired_choices]
   has [meet_expanded_head_keeps], what a meet keeps whatever the values,
   and the contract of a meet on the admitted runs. *)
Definition meet_with_checked_join_sound_on_statement : Prop :=
  ∀ (join_depth : nat) (fuel : fuels) (meet_fuel : nat),
    let join :=
      checked_join_scoped_envs Join_env.repaired_choices join_depth fuel
    in
    meet_expanded_head_keeps
      (Meet.meet_expanded_head join repaired_choices meet_fuel)
    ∧ meet_expanded_head_sound_on run_admitted
        (Meet.meet_expanded_head join repaired_choices meet_fuel).
