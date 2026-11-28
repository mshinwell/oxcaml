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

(* The meet made with the join that checks what it adds: its contract,
   on the runs that have tags in range and values for the variables
   that may occur in terms.

   This file is to be reviewed: the definition of the predicate and
   the statements. The join with the check is in
   FlambdaJoinMeetChecked.v, which is to be reviewed too. The proofs
   are in FlambdaJoinMeetCheckedProofs.v, which needs no review.

   WHAT THE THEOREM IS OF. It is of the meet of expanded types MADE
   WITH THE JOIN THAT CHECKS ([checked_join_scoped_envs]). It is not
   of the compiler's meet. It is not of the model's own meet
   ([model_meet_expanded_head], FlambdaJoinMeet.v), which is made
   with the model's join: nothing here says that the two meets answer
   alike. And the model's join is a text of the compiler's n-way
   join, which the flag -flambda2-join-algorithm n-way selects in the
   runs counted below. The compiler's ordinary default path is the
   binary join, of which the model has no text.

   The check, at a join (FlambdaJoinMeetChecked.v): (a) the last
   phase of the join defines no variable; (b) every name to which
   the last phase gives an equation has an equation in the level cut
   from each environment joined. Where the check fails the join
   answers nothing, and so does a meet that called it.

   REACH (the tester's count of 27 November 2026 on the 1021 .fl test
   units of the tree; the compiler's Simplify with the n-way join,
   which is not the default; counted in the compiler, not in the
   model; the numbers are for the default level and for -O3). The
   check holds at every n-way join inside each meet operation that
   Simplify makes: 62480 and 67100 operations. Of those joins, 1003
   and 1117 of meet_disjunction and 3077 and 3228 of meet_row_like
   give no equation; 801 and 910 of meet_row_like give an equation,
   and part (b) holds. The units are tests of the tree, not programs
   with the standard library. THE COUNT IS OF THOSE UNITS AND OF NO
   OTHER TERM: the check does not hold of every term. In a term that
   the tester wrote to look for it (e_block_two_same_fields, a test
   outside this tree; the n-way join, at -O3) the meet at the load of
   a field has a join that defines a variable. The block loaded is
   one of two blocks; the field of the first is a pair of x and x,
   the field of the second a pair of y and y; the join makes one
   variable for the two fields of the pair. Part (a) of the check
   fails there, and nothing is stated here of that meet. Of the
   joins of the uses of a
   continuation, which no meet calls and of which nothing is stated
   here, each counted with the meets inside it: the check holds at
   every join of 2014 and 2397; part (a) fails at some join, and part
   (b) at none, of 422 and 556; of 80 and 180, part (a) fails at some
   join and part (b) fails at some join, which need not be the same
   join.

   The predicate on runs ([run_admitted]). Every block that a
   [Simple] evaluates to, where the environment knows each variable
   of the [Simple], has its tag in range ([blocks_have_tags],
   FlambdaJoinSpec.v). A symbol is such a [Simple], since it has no
   variable: so the static block of every symbol has its tag in
   range, whether or not the environment has the symbol. And every
   variable that may occur in terms has a value ([bound_in_terms],
   FlambdaTypingEnvSpec.v). A variable that exists only in types may
   have no value. A valuation in range, WITH A STATIC ENVIRONMENT IN
   RANGE, that agrees with a machine which binds the variables that
   may occur in terms, has the predicate
   ([in_range_run_admitted_statement]).

   What is stated.
   - The predicate is handed on by the five ways in which the
     functions of the meet make a satisfied environment
     ([run_admitted_handed_on_statement]; [handed_on],
     FlambdaMeetRunsSpec.v).
   - Where the join that checks answers, the model's join answers
     the same ([checked_join_answers_as_model_statement]).
   - The join that checks, with the repaired test for recovering
     relations, has the contract of a join on the runs that have the
     predicate ([checked_join_sound_on_statement];
     [join_scoped_envs_sound_on], FlambdaMeetRunsSpec.v).
   - So the meet of expanded types made with it has the contract of
     a meet on those runs, at every fuel
     ([meet_with_checked_join_sound_on_statement]).

   What is NOT here.
   - Nothing is said of a meet in which a join defines a variable or
     gives an equation to a name that some level joined has no
     equation for: the join that checks answers nothing there. The
     two instances of FlambdaJoinMeetCarriedSpec.v are such meets.
   - Part (b) of the check is stronger than what the proof may need.
     It refuses a variable that holds the result of a relation which
     the join recovers, if a level joined has no equation for it.
   - The check runs the join a second time. It is a device of the
     statement and not a proposal for the compiler.
   - The join is the one with the repaired test for recovering
     relations ([Join_env.repaired_choices], FlambdaJoinEnv.v), which
     is not the compiler's; the meet has the choices that are to be
     proved ([repaired_choices], FlambdaMeetExamplesSpec.v).
   - Nothing is said of the join of the uses of a continuation, which
     Simplify calls and no meet calls.
   - As in the signed files, nothing is said of a meet that does not
     answer. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList OxCamlOption.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaMapSpec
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

(* Every block that a [Simple] evaluates to, where the environment
   knows each variable of the [Simple], has its tag in range (so the
   static block of every symbol has: a symbol has no variable); and
   the variables that may occur in terms have values. *)
Definition run_admitted : run_predicate :=
  fun statics valuation tenv =>
    blocks_have_tags (knows tenv) statics valuation
    ∧ bound_in_terms tenv valuation.

(* It is handed on. *)
Definition run_admitted_handed_on_statement : Prop := handed_on run_admitted.

(* A valuation in range, with a static environment in range, that
   agrees with a machine which binds the variables that may occur in
   terms, has it. *)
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

(* Where it answers, the model's join answers the same. *)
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

(* With the repaired test for recovering relations, it has the
   contract of a join on the runs that have the predicate. *)
Definition checked_join_sound_on_statement : Prop :=
  ∀ (join_depth : nat) (fuel : fuels),
    join_scoped_envs_sound_on run_admitted
      (checked_join_scoped_envs Join_env.repaired_choices join_depth fuel).

(* ======================================================================== *)
(* The meet made with it                                                    *)
(* ======================================================================== *)

(* The meet of expanded types made with the join that checks keeps
   what a meet keeps, and has the contract of a meet on the runs that
   have the predicate, whatever the depth of the join and the fuel. *)
Definition meet_with_checked_join_sound_on_statement : Prop :=
  ∀ (join_depth : nat) (fuel : fuels) (meet_fuel : nat),
    let join :=
      checked_join_scoped_envs Join_env.repaired_choices join_depth fuel
    in
    meet_expanded_head_keeps
      (Meet.meet_expanded_head join repaired_choices meet_fuel)
    ∧ meet_expanded_head_sound_on run_admitted
        (Meet.meet_expanded_head join repaired_choices meet_fuel).
