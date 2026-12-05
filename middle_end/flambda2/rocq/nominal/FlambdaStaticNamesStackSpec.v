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


(* The machine with a stack commutes with a renaming of symbols and
   code ids.

   FlambdaTrapSpec.v has a machine with a stack of exception handlers
   and of calls ([stack_step]). FlambdaStaticNamesSpec.v has the action
   of a renaming of symbols and code ids
   (FlambdaStaticNamesSpec.static_renaming) on a state. This file
   gives the action on a stack and on what a step of that machine
   comes to. It states, at every state and every stack: the step of a
   state renamed, under the stack renamed, is the step of the state
   under the stack, renamed; a run of the state renamed, under the
   stack renamed, is the run of the state under the stack, renamed; a
   state has a behaviour under a stack exactly when the state renamed
   has the behaviour renamed under the stack renamed; and the action
   leaves the stack that a unit starts with as it is.
   FlambdaTrapSpec.v states the step, the run and the behaviours under
   a renaming of variables and continuations
   ([stack_step_equivariant_statement] and the two after it).
   The proofs are in FlambdaStaticNamesStackProofs.v. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaMapSpec
  FlambdaSemanticsSpec FlambdaNominalSpec FlambdaStaticNamesSpec
  FlambdaTrapSpec.
Import ListNotations.

(* ======================================================================== *)
(* The action on a stack                                                    *)
(* ======================================================================== *)

(* An entry of the stack. A handler installed, and what the return
   continuation of a call stands for, are continuation values, and are
   relabelled as such. The extra arguments of a call, and the arguments
   that remain of an over-application, are values, and are relabelled.
   The two continuations of the code of a call in progress and the
   arities are kept. *)
Definition relabel_stack_entry (r : static_renaming) (entry : stack_entry)
    : stack_entry :=
  match entry with
  | Trap c => Trap (relabel_cont_value r c)
  | Call ret exn return_to extra =>
    Call ret exn (relabel_cont_value r return_to)
      (map (relabel_value r) extra)
  | Call_then ret exn remaining remaining_arity return_arity return_to
      extra =>
    Call_then ret exn (map (relabel_value r) remaining) remaining_arity
      return_arity (relabel_cont_value r return_to)
      (map (relabel_value r) extra)
  end.

Definition relabel_stack (r : static_renaming) (st : stack) : stack :=
  map (relabel_stack_entry r) st.

(* What a step of the machine comes to. Of a step, the next state and
   the stack are relabelled. Of an exit, the values and the heap are
   relabelled, and the continuation is kept. [Stack_undefined] is
   kept. *)
Definition relabel_stack_result (r : static_renaming) (result : stack_result)
    : stack_result :=
  match result with
  | Stack_step s st => Stack_step (relabel_state r s) (relabel_stack r st)
  | Stack_exit k vs hp =>
    Stack_exit k (map (relabel_value r) vs) (relabel_heap r hp)
  | Stack_undefined => Stack_undefined
  end.

(* ======================================================================== *)
(* A step, a run and the behaviours                                         *)
(* ======================================================================== *)

(* A step of the state renamed, under the stack renamed, is the step
   of the state under the stack, renamed. *)
Definition stack_step_relabelled_statement : Prop :=
  ∀ (r : static_renaming) (s : state) (st : stack),
    stack_step (relabel_state r s) (relabel_stack r st)
    = relabel_stack_result r (stack_step s st).

(* A run of at most [fuel] steps of the state renamed, under the
   stack renamed, is the run of at most [fuel] steps of the state
   under the stack, renamed. *)
Definition stack_run_relabelled_statement : Prop :=
  ∀ (r : static_renaming) (fuel : nat) (s : state) (st : stack),
    stack_run fuel (relabel_state r s) (relabel_stack r st)
    = relabel_stack_result r (stack_run fuel s st).

(* A state has a behaviour under a stack exactly when the state
   renamed has the behaviour renamed under the stack renamed. *)
Definition stack_behaves_relabelled_statement : Prop :=
  ∀ (r : static_renaming) (s : state) (st : stack) (b : behaviour),
    stack_behaves (relabel_state r s) (relabel_stack r st)
      (relabel_behaviour r b)
    <-> stack_behaves s st b.

(* The stack that a unit starts with holds no symbol and no code id:
   the action leaves it as it is. *)
Definition initial_stack_relabelled_statement : Prop :=
  ∀ (r : static_renaming) (unit_exn : continuation),
    relabel_stack r (initial_stack unit_exn) = initial_stack unit_exn.
