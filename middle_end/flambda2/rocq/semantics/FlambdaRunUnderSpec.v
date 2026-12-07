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

(* A unit run under a continuation environment, and the unit run on its own.

   This file is to be reviewed: [same_but_conts], [static_code_closed],
   [step_result_behaves] and the four statements.

   Here the unit run on its own starts from no continuation, the run
   under [base] from the continuation environment [base], and both from
   the same term, variables, static environment and heap. Until the run
   on its own exits by a way out, the states of the two runs are the same
   but for their continuation environments ([same_but_conts]). There the
   run under [base] applies the binding in [base] of the continuation of
   the exit to its values, or exits too if [base] does not bind it.

   The statements assume that the code of the term is closed, and that so
   is the code of the static environment that the runs start from
   ([static_code_closed]). A call binds only the return and exception
   continuations in the body, so applying a continuation that is unbound
   there exits even if [base] binds its name. The empty static
   environment and that of a unit's imports
   (FlambdaImportsSpec.imports_statics) bind no code. Nothing is asked of
   [base].

   The statements let a statement about the world that a unit leaves at
   its exit (FlambdaExitWorldSpec.exits_world) be used of the unit
   followed by something that runs in that world. The README.md of
   middle_end/flambda2/rocq/ explains the terms way out, exit, behaviour
   and closed code. The proofs are in FlambdaRunUnderProofs.v. *)

From Stdlib Require Import List.
From OxCamlStdlib Require Import OxCamlLogic.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaValueSpec
  FlambdaSemanticsSpec FlambdaBindersSpec FlambdaExitWorldSpec.
Import ListNotations.

(* Two states that are the same but for their continuation environments. *)
Definition same_but_conts (s s' : state) : Prop :=
  state_expr s = state_expr s'
  ∧ state_vars s = state_vars s'
  ∧ state_statics s = state_statics s'
  ∧ state_heap s = state_heap s'
  ∧ state_reads s = state_reads s'.

(* Every piece of code that the static environment binds is closed. An
   environment that binds no code passes. *)
Definition static_code_closed (statics : static_env) : Prop :=
  Forall (fun binding => code_is_closed (snd binding) = true)
    (static_code statics).

(* If the unit reaches a state on its own, the run under [base] reaches,
   in as many steps, a state that is the same but for its continuations. *)
Definition run_under_statement : Prop :=
  ∀ (base : cont_env) (e : expr) (vars : env) (statics : static_env)
    (hp : heap) (rd : read_record) (n : nat) (s : state),
    (* CR-someday mshinwell: The four statements of this file leave out runs
       whose term, or whose initial static environment, has code that is
       not closed. *)
    code_closed e = true ->
    static_code_closed statics ->
    run n (State e vars [] statics hp rd) = Step s ->
    ∃ s' : state,
      run n (State e vars base statics hp rd) = Step s'
      ∧ same_but_conts s s'.

(* If the unit exits on its own, the run under [base] reaches the same
   state but for its continuations. Its next step applies to the exit
   values the binding in [base] of the continuation of the exit, or is the
   same exit if [base] does not bind that continuation. *)
Definition exit_under_statement : Prop :=
  ∀ (base : cont_env) (e : expr) (vars : env) (statics : static_env)
    (hp : heap) (rd : read_record) (n : nat) (last : state) (k : continuation)
    (vs : list value) (hp' : heap) (rd' : read_record),
    code_closed e = true ->
    static_code_closed statics ->
    run n (State e vars [] statics hp rd) = Step last ->
    step last = Exit k vs hp' rd' ->
    ∃ last' : state,
      run n (State e vars base statics hp rd) = Step last'
      ∧ same_but_conts last last'
      ∧ step last'
        = apply_cont_value (resolve k base) vs (state_statics last) hp' rd'.

(* If the unit goes wrong on its own, so does the run under [base], in as
   many steps. *)
Definition wrong_under_statement : Prop :=
  ∀ (base : cont_env) (e : expr) (vars : env) (statics : static_env)
    (hp : heap) (rd : read_record) (n : nat),
    code_closed e = true ->
    static_code_closed statics ->
    run n (State e vars [] statics hp rd) = Undefined ->
    run n (State e vars base statics hp rd) = Undefined.

(* The behaviours of the result of a step are those of the state that it
   steps to, the exit if it is an exit, and going wrong if it is
   [Undefined]. *)
Definition step_result_behaves (result : step_result) (b : behaviour)
    : Prop :=
  match result with
  | Step s => behaves s b
  | Exit k vs hp rd => b = Exits k vs hp
  | Undefined => b = Goes_wrong
  end.

(* If the unit exits on its own, the run under [base] has the behaviours of
   the continuation of the exit, resolved in [base] and applied in the world
   of the exit. If the unit goes wrong or diverges, so does that run. *)
Definition behaves_under_statement : Prop :=
  ∀ (base : cont_env) (e : expr) (vars : env) (statics : static_env)
    (hp : heap) (rd : read_record),
    code_closed e = true ->
    static_code_closed statics ->
    let alone := State e vars [] statics hp rd in
    let under := State e vars base statics hp rd in
    (∀ (w : exit_world) (b : behaviour),
      exits_world alone w ->
      behaves under b
      <-> step_result_behaves
            (apply_cont_value (resolve (exit_cont w) base) (exit_values w)
               (exit_statics w) (exit_heap w) (exit_reads w))
            b)
    ∧ (behaves alone Goes_wrong -> behaves under Goes_wrong)
    ∧ (behaves alone Diverges -> behaves under Diverges).
