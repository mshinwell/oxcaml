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

(* The join that the meet calls, with a check of what it adds.

   This is not a function of the compiler. It is the model's join
   ([model_join_scoped_envs], FlambdaJoinMeet.v, which is
   [Join_env.cut_and_n_way_join] of types/env/join_env.ml), made to
   answer nothing where its last phase defines a variable or gives an
   equation to a name that has no equation in the level cut from some
   environment joined. Where it answers, it answers what the model's
   join answers. It is here so that a statement can be made of a meet
   whose joins all pass the check (FlambdaJoinMeetCheckedSpec.v).

   How the check reads what the last phase adds. The last phase
   ([Join_env.define_or_eliminate_variables_and_add_equations])
   defines variables in the environment of the meet and then adds two
   environment extensions to it. The join is run a second time with
   functions that only write down what they are asked ([recording],
   FlambdaJoinAddsSpec.v) and that answer the first environment where
   they are asked for the typing environment. The last phase asks for
   it once, after the variables brought in are defined, to choose
   aliases; so where no variable is brought in, what is written down
   is what the join adds to the environment of the meet. The check
   refuses a run that writes down a variable, so it reads the two
   extensions only of a run in which that is so. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlOption.
From OxCamlFlambda2 Require Import FlambdaTermLanguage
  FlambdaContainerTypesSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar FlambdaTypingEnv
  FlambdaJoinEnv FlambdaJoinSpec FlambdaJoinEnvSpec FlambdaJoinAddsSpec
  FlambdaJoinTypes FlambdaMeetGrammar FlambdaExpandHead FlambdaMeetEnv
  FlambdaMeet FlambdaMeetSpec FlambdaJoinMeet.
Import ListNotations.

(* The level cut from each environment joined has an equation for the
   name. *)
Definition equation_everywhere (joined : Joined_envs.t) (n : name) : bool :=
  forallb
    (fun entry => Keyed.is_bound name_eqb n (snd (snd entry)))
    joined.

(* The same for each name of an equation of an environment
   extension. *)
Definition extension_everywhere (joined : Joined_envs.t)
    (extension : env_extension) : bool :=
  match extension with
  | Env_extension equations =>
    forallb (fun equation => equation_everywhere joined (fst equation))
      equations
  end.

(* What a run of the join wrote down passes the check: no variable,
   and extensions whose names have an equation in every level. *)
Definition written_passes (joined : Joined_envs.t) (written : recorded)
    : bool :=
  match recorded_variables written with
  | [] => forallb (extension_everywhere joined) (recorded_extensions written)
  (* CR-someday mshinwell: This arm refuses every run whose last phase
     defines a variable. The inner join of
     [example_nested_join_names_statement] (FlambdaJoinMeetExamplesSpec.v)
     is one: it makes one variable for both fields of a pair. *)
  | _ :: _ => false
  end.

Section Checked.

Variable join_choices : Join_env.choices.
Variable join_depth : nat.
Variable fuel : fuels.

(* What the join writes down, run in the first environment with the
   functions that only write down. *)
Definition written_by_join (cut_after : Scope.t) (menv : Meet_env.t)
    (tenv : Typing_env.t) (envs : list Typing_env.t)
    : option (Joined_envs.t * recorded) :=
  let* joined := Join_env.cut_for_joins cut_after (Index.number envs) in
  let avoid :=
    Meet_env.names_to_avoid menv ++ Join_env.variables_of_env tenv
    ++ flat_map Join_env.variables_of_env envs
  in
  let* '(written, _, _) :=
    Join_env.cut_and_n_way_join0 (recording tenv)
      (join_parameters join_depth) (fuel_of_env fuel) join_choices
      (model_join_of_types join_depth fuel) tt avoid nothing_recorded tenv
      joined
  in
  Some (joined, written).

(* The model's join, where what it writes down passes the check. *)
Definition checked_join_scoped_envs : join_scoped_envs :=
  fun meet_head cut_after menv tenv envs =>
    let* result :=
      model_join_scoped_envs join_choices join_depth fuel meet_head cut_after
        menv tenv envs
    in
    let* '(joined, written) := written_by_join cut_after menv tenv envs in
    if written_passes joined written then Some result else None.

End Checked.
