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

(* This file states facts about the answers of a relation between worlds,
   and about a refinement put before a rebuilding, in the model only. The
   proofs are in FlambdaModelAnswersOfProofs.v. README.md explains the terms
   model and in range.

   [e'] is a rebuilding of [e] at answers [after] when the judgement
   [rebuilt_under] (FlambdaModelExitsSpec.v) holds. A start of the judgement
   for [e] is a start under the typing environment for some valuation
   ([starts]), with closed static code and in range for [e]. A world
   ([exit_world], FlambdaExitWorldSpec.v) is what an exit leaves.

   The statements:
   - [refines_world_from_rebuilt_statement]: a refinement at [R] gives a
     rebuilding at [answers_of R];
   - [rebuilt_refines_world_from_statement]: the converse, where [R] relates
     the world of every exit of [e] to some world;
   - [rebuilt_answers_of_iff_statement]: the two are equivalent where [R]
     relates every world to some world;
   - given a refinement of [e] by [e1], with every start of the judgement
     for [e] in range for [e1], three statements give conditions under which
     a rebuilding of [e1] is a rebuilding of [e] at the same answers;
   - [answers_of_same_exit_stable_statement] and
     [answers_same_not_stable_statement]: [answers_of same_exit] permits the
     same endings at two worlds that [same_exit] relates, but [answers_same]
     need not. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaValueSpec
  FlambdaHeapSpec FlambdaSemanticsSpec FlambdaExitWorldSpec
  FlambdaWellFormedSpec FlambdaRangeSpec FlambdaRunUnderSpec.
From OxCamlFlambda2Types Require Import FlambdaTypingEnv.
From SimplifyAgainstModel Require Import FlambdaModelExitsSpec.
Import ListNotations.

(* ======================================================================== *)
(* The answers of a relation between worlds                                 *)
(* ======================================================================== *)

(* At an exit of the term that leaves the world [w], these answers permit
   the rebuilt term only to leave a world [w'] with [R w w']. *)
Definition answers_of (R : exit_world -> exit_world -> Prop) : answers :=
  fun (_ : env) (w : exit_world) (o : ending) =>
    ∃ w' : exit_world, o = Leaves w' ∧ R w w'.

(* From every start of the judgement for [e], the state of [e'] refines
   that of [e] at [R] ([refines_world], FlambdaExitWorldSpec.v). Both terms
   run with no continuation bound ([alone]) from the same variables, static
   environment, heap and read record. *)
Definition refines_world_from
    (good : Typing_env.t -> static_env -> env -> Prop) (tenv : Typing_env.t)
    (R : exit_world -> exit_world -> Prop) (e e' : expr) : Prop :=
  ∀ (vars : env) (statics : static_env) (hp : heap) (rd : read_record)
    (valuation : env),
    starts good tenv statics vars valuation ->
    static_code_closed statics ->
    start_in_range e vars statics hp ->
    refines_world R (alone e vars statics hp rd) (alone e' vars statics hp rd).

(* From every start of the judgement for [e], [R] relates the world that
   an exit of [e] leaves to some world. *)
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

(* A refinement at [R] from the starts of the judgement gives a rebuilding
   at [answers_of R]. *)
Definition refines_world_from_rebuilt_statement : Prop :=
  ∀ (good : Typing_env.t -> static_env -> env -> Prop) (tenv : Typing_env.t)
    (R : exit_world -> exit_world -> Prop) (e e' : expr),
    refines_world_from good tenv R e e' ->
    rebuilt_under good tenv (answers_of R) e e'.

(* Under [exits_related], a rebuilding at [answers_of R] gives a refinement
   at [R]. Without it, where [e] leaves a world that [R] relates to no world,
   the judgement permits no ending of [e'], while the refinement asks [e'] to
   leave a related world. *)
Definition rebuilt_refines_world_from_statement : Prop :=
  ∀ (good : Typing_env.t -> static_env -> env -> Prop) (tenv : Typing_env.t)
    (R : exit_world -> exit_world -> Prop) (e e' : expr),
    exits_related good tenv R e ->
    rebuilt_under good tenv (answers_of R) e e' ->
    refines_world_from good tenv R e e'.

(* Where [R] relates every world to some world, as a reflexive relation
   does, a rebuilding at [answers_of R] and a refinement at [R] are
   equivalent. *)
Definition rebuilt_answers_of_iff_statement : Prop :=
  ∀ (good : Typing_env.t -> static_env -> env -> Prop) (tenv : Typing_env.t)
    (R : exit_world -> exit_world -> Prop) (e e' : expr),
    (∀ w : exit_world, ∃ w' : exit_world, R w w') ->
    (rebuilt_under good tenv (answers_of R) e e'
     <-> refines_world_from good tenv R e e').

(* ======================================================================== *)
(* A refinement, then a rebuilding                                          *)
(* ======================================================================== *)

(* Where [R] is reflexive and transitive, [e1] refines [e] at [R] from every
   start of the judgement for [e], and each such start is in range for [e1],
   a rebuilding of [e1] at [answers_of R] is a rebuilding of [e] at
   [answers_of R]. *)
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

(* Suppose [e1] refines [e] at [R] from every start of the judgement for [e],
   and each such start is in range for [e1]. For every [vars] and every pair
   with [R w w1], assume that [after] permits for [w] every ending it permits
   for [w1], and permits some ending for [w1] if it permits one for [w].
   Then a rebuilding of [e1] at [after] is a rebuilding of [e] at [after]. *)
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

(* As above, with one condition on [after] in the place of the two: for
   every [vars] and every two worlds with [R w w1], [after] permits the same
   endings for [w] and for [w1]. *)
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

(* [answers_of same_exit] permits the same endings for two worlds that
   [same_exit] (FlambdaExitWorldSpec.v) relates, which have the same
   continuation, values and heap. *)
Definition answers_of_same_exit_stable_statement : Prop :=
  ∀ (vars : env) (w w1 : exit_world) (o : ending),
    same_exit w w1 ->
    (answers_of same_exit vars w o <-> answers_of same_exit vars w1 o).

(* [answers_same] (FlambdaModelExitsSpec.v) permits for a world [w] only
   the ending [Leaves w]. Two worlds that [same_exit] relates can differ in
   one static binding, so [answers_same] does not have the condition of
   [rebuilt_under_after_refinement_alike_statement] at [same_exit]. *)
Definition answers_same_not_stable_statement : Prop :=
  ~ (∀ (vars : env) (w w1 : exit_world) (o : ending),
       same_exit w w1 -> (answers_same vars w o <-> answers_same vars w1 o)).
