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

(* Simplify's judgement on a rebuilt term, compared with refinement at a
   relation between the worlds of two exits; and the conditions under
   which a refinement may be put before a rebuilding.

   This file names the model only; it moves to the model's folder
   later. It is to be reviewed: [answers_of], [refines_world_from] and
   [exits_related], and the statements, against
   FlambdaModelExitsSpec.rebuilt_under and
   FlambdaExitWorldSpec.refines_world.

   FlambdaModelExitsSpec.rebuilt_under compares a term [e] with its
   rebuilt term [e']. A start of the judgement for [e] has variables
   and a static environment that some valuation makes a start under
   the typing environment (FlambdaModelExitsSpec.starts); the static
   code of the static environment is closed; and the start is in range
   for [e] ([start_in_range]). Both terms run from that start with no
   continuation bound. The answers of the judgement say which endings
   of [e'] are permitted, for the variables of the start and the world
   that an exit of [e] leaves.

   A relation [R] between worlds is read from the world of an exit of
   [e] to the world of an exit of [e']. [answers_of R] permits [e'] to
   leave a world to which [R] relates the world of [e], and permits no
   other ending. [refines_world_from good tenv R e e'] is
   FlambdaExitWorldSpec.refines_world at [R], from the state of [e] to
   the state of [e'], from every start of the judgement for [e]: for
   every world [w] that [e] leaves, [e'] leaves a world [w'] with
   [R w w']; [e'] ends only if [e] exits or goes wrong; where [e] goes
   wrong, nothing is asked of [e'].

   The statements are in three groups.
   - The two implications between a rebuilding at [answers_of R] and
     the refinement at [R]. The refinement gives the rebuilding, for
     every [R]. The rebuilding gives the refinement where [R] relates
     the world of every exit of [e] to some world.
   - A refinement before a rebuilding. Each of the three statements
     has the premises that [e1] refines [e] at [R] from every start of
     the judgement for [e], and that each such start is in range for
     [e1]; each concludes that a rebuilding of [e1] is a rebuilding of
     [e], at the same answers. They differ in what they ask of the
     answers: that they are [answers_of R] with [R] reflexive and
     transitive; two conditions on the answers and [R]; or one
     stronger condition.
   - Two facts about answers at FlambdaExitWorldSpec.same_exit. For two
     worlds that [same_exit] relates, [answers_of same_exit] permits
     the same endings. Two such worlds can have different static
     environments, and FlambdaModelExitsSpec.answers_same then permits
     different endings for them.

   The proofs are in FlambdaModelAnswersOfProofs.v. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaValueSpec
  FlambdaHeapSpec FlambdaSemanticsSpec FlambdaExitWorldSpec
  FlambdaWellFormedSpec FlambdaRangeSpec FlambdaRunUnderSpec.
From OxCamlFlambda2Types Require Import FlambdaTypingEnv.
From SimplifyAgainstModel Require Import FlambdaModelExitsSpec.
Import ListNotations.

(* ======================================================================== *)
(* The answers of a relation between worlds                                 *)
(* ======================================================================== *)

(* For an exit of the term that leaves the world [w], these answers
   permit the rebuilt term to leave a world [w'] such that [R w w']
   holds. They permit no other ending: they never permit [Fails], and
   where [R] relates [w] to no world they permit no ending. They do not
   read the variables of the start. *)
Definition answers_of (R : exit_world -> exit_world -> Prop) : answers :=
  fun (_ : env) (w : exit_world) (o : ending) =>
    ∃ w' : exit_world, o = Leaves w' ∧ R w w'.

(* From every start of the judgement for [e], the state of [e']
   refines the state of [e] at [R] (FlambdaExitWorldSpec.refines_world):
   for every world [w] that [e] leaves, [e'] leaves a world [w'] with
   [R w w'], and [e'] ends only if [e] exits or goes wrong. Both terms
   start with the same variables, static environment, heap and read
   record, and with no continuation bound
   (FlambdaModelExitsSpec.alone). A start of the judgement for [e]:
   some valuation makes the variables and the static environment a
   start under [tenv] ([starts]), the static code is closed, and the
   start is in range for [e] ([start_in_range]). *)
Definition refines_world_from
    (good : Typing_env.t -> static_env -> env -> Prop) (tenv : Typing_env.t)
    (R : exit_world -> exit_world -> Prop) (e e' : expr) : Prop :=
  ∀ (vars : env) (statics : static_env) (hp : heap) (rd : read_record)
    (valuation : env),
    starts good tenv statics vars valuation ->
    static_code_closed statics ->
    start_in_range e vars statics hp ->
    refines_world R (alone e vars statics hp rd) (alone e' vars statics hp rd).

(* From every start of the judgement, [R] relates the world that an
   exit of [e] leaves to some world. *)
Definition exits_related
    (good : Typing_env.t -> static_env -> env -> Prop) (tenv : Typing_env.t)
    (R : exit_world -> exit_world -> Prop) (e : expr) : Prop :=
  ∀ (vars : env) (statics : static_env) (hp : heap) (rd : read_record)
    (valuation : env) (w : exit_world),
    starts good tenv statics vars valuation ->
    static_code_closed statics ->
    start_in_range e vars statics hp ->
    exits_world (alone e vars statics hp rd) w ->
    ∃ w' : exit_world, R w w'.

(* ======================================================================== *)
(* The two implications between rebuilding and refinement                   *)
(* ======================================================================== *)

(* Where [e'] refines [e] at [R] from the starts of the judgement, [e']
   is a rebuilding of [e] at [answers_of R]. The statement has no
   premise on [R]. *)
Definition refines_world_from_rebuilt_statement : Prop :=
  ∀ (good : Typing_env.t -> static_env -> env -> Prop) (tenv : Typing_env.t)
    (R : exit_world -> exit_world -> Prop) (e e' : expr),
    refines_world_from good tenv R e e' ->
    rebuilt_under good tenv (answers_of R) e e'.

(* Where [exits_related good tenv R e] holds and [e'] is a rebuilding
   of [e] at [answers_of R], [e'] refines [e] at [R] from the starts
   of the judgement. The premise is needed: at a start where [e]
   leaves a world that [R] relates to no world, the judgement permits
   no ending of [e'], and the refinement asks that [e'] leaves a world
   that [R] relates to it. *)
Definition rebuilt_refines_world_from_statement : Prop :=
  ∀ (good : Typing_env.t -> static_env -> env -> Prop) (tenv : Typing_env.t)
    (R : exit_world -> exit_world -> Prop) (e e' : expr),
    exits_related good tenv R e ->
    rebuilt_under good tenv (answers_of R) e e' ->
    refines_world_from good tenv R e e'.

(* Where [R] relates every world to some world, [e'] is a rebuilding
   of [e] at [answers_of R] exactly when [e'] refines [e] at [R] from
   the starts of the judgement for [e]. A reflexive relation relates
   every world to itself, and so has the premise. *)
Definition rebuilt_answers_of_iff_statement : Prop :=
  ∀ (good : Typing_env.t -> static_env -> env -> Prop) (tenv : Typing_env.t)
    (R : exit_world -> exit_world -> Prop) (e e' : expr),
    (∀ w : exit_world, ∃ w' : exit_world, R w w') ->
    (rebuilt_under good tenv (answers_of R) e e'
     <-> refines_world_from good tenv R e e').

(* ======================================================================== *)
(* A refinement, then a rebuilding                                          *)
(* ======================================================================== *)

(* Where [R] is reflexive and transitive, [e1] refines [e] at [R] from
   every start of the judgement for [e], each such start is in range
   for [e1], and [e'] is a rebuilding of [e1] at [answers_of R], [e']
   is a rebuilding of [e] at [answers_of R], with the same [good] and
   [tenv]. *)
Definition rebuilt_answers_of_after_refinement_statement : Prop :=
  ∀ (good : Typing_env.t -> static_env -> env -> Prop) (tenv : Typing_env.t)
    (R : exit_world -> exit_world -> Prop) (e e1 e' : expr),
    (∀ w : exit_world, R w w) ->
    (∀ w1 w2 w3 : exit_world, R w1 w2 -> R w2 w3 -> R w1 w3) ->
    (∀ (vars : env) (statics : static_env) (hp : heap) (rd : read_record)
       (valuation : env),
       starts good tenv statics vars valuation ->
       static_code_closed statics ->
       start_in_range e vars statics hp ->
       refines_world R (alone e vars statics hp rd)
         (alone e1 vars statics hp rd)
       ∧ start_in_range e1 vars statics hp) ->
    rebuilt_under good tenv (answers_of R) e1 e' ->
    rebuilt_under good tenv (answers_of R) e e'.

(* The general form. Take, for the variables of every start and every
   two worlds [w] and [w1] with [R w w1], two conditions on [after]:
   every ending that [after] permits for [w1] it permits for [w]; and
   where [after] permits some ending for [w], it permits some ending
   for [w1]. Where [after] has both, [e1] refines [e] at [R] from every
   start of the judgement for [e], each such start is in range for
   [e1], and [e'] is a rebuilding of [e1] at [after], [e'] is a
   rebuilding of [e] at [after], with the same [good] and [tenv]. *)
Definition rebuilt_under_after_refinement_statement : Prop :=
  ∀ (good : Typing_env.t -> static_env -> env -> Prop) (tenv : Typing_env.t)
    (after : answers) (R : exit_world -> exit_world -> Prop)
    (e e1 e' : expr),
    (∀ (vars : env) (statics : static_env) (hp : heap) (rd : read_record)
       (valuation : env),
       starts good tenv statics vars valuation ->
       static_code_closed statics ->
       start_in_range e vars statics hp ->
       refines_world R (alone e vars statics hp rd)
         (alone e1 vars statics hp rd)
       ∧ start_in_range e1 vars statics hp) ->
    (∀ (vars : env) (w w1 : exit_world) (o : ending),
       R w w1 -> after vars w1 o -> after vars w o) ->
    (∀ (vars : env) (w w1 : exit_world),
       R w w1 -> (∃ o : ending, after vars w o) ->
       ∃ o : ending, after vars w1 o) ->
    rebuilt_under good tenv after e1 e' ->
    rebuilt_under good tenv after e e'.

(* The form with one condition on [after] in the place of the two.
   Where [e1] refines [e] at [R] from every start of the judgement for
   [e], each such start is in range for [e1], [after] permits the same
   endings for [w] and for [w1] for the variables of every start and
   every two worlds with [R w w1], and [e'] is a rebuilding of [e1] at
   [after], [e'] is a rebuilding of [e] at [after], with the same
   [good] and [tenv]. *)
Definition rebuilt_under_after_refinement_alike_statement : Prop :=
  ∀ (good : Typing_env.t -> static_env -> env -> Prop) (tenv : Typing_env.t)
    (after : answers) (R : exit_world -> exit_world -> Prop)
    (e e1 e' : expr),
    (∀ (vars : env) (statics : static_env) (hp : heap) (rd : read_record)
       (valuation : env),
       starts good tenv statics vars valuation ->
       static_code_closed statics ->
       start_in_range e vars statics hp ->
       refines_world R (alone e vars statics hp rd)
         (alone e1 vars statics hp rd)
       ∧ start_in_range e1 vars statics hp) ->
    (∀ (vars : env) (w w1 : exit_world) (o : ending),
       R w w1 -> (after vars w o <-> after vars w1 o)) ->
    rebuilt_under good tenv after e1 e' ->
    rebuilt_under good tenv after e e'.

(* ======================================================================== *)
(* Answers at [same_exit]                                                   *)
(* ======================================================================== *)

(* For two worlds that FlambdaExitWorldSpec.same_exit relates, which
   have the same continuation, values and heap, [answers_of same_exit]
   permits the same endings. *)
Definition answers_of_same_exit_stable_statement : Prop :=
  ∀ (vars : env) (w w1 : exit_world) (o : ending),
    same_exit w w1 ->
    (answers_of same_exit vars w o <-> answers_of same_exit vars w1 o).

(* FlambdaModelExitsSpec.answers_same permits, for a world [w], the
   ending [Leaves w] only. Two worlds can have the same continuation,
   values and heap and differ in one static binding. So [answers_same]
   does not have the condition of
   [rebuilt_under_after_refinement_alike_statement] at [same_exit]:
   it does not permit the same endings for every two worlds that
   [same_exit] relates. *)
Definition answers_same_not_stable_statement : Prop :=
  ~ (∀ (vars : env) (w w1 : exit_world) (o : ending),
       same_exit w w1 -> (answers_same vars w o <-> answers_same vars w1 o)).
