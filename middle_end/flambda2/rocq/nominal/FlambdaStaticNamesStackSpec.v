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


(* The machine with a stack commutes with a renaming of symbols and code ids.

   The machine with a stack of exception handlers and of calls is
   [stack_step], and the action of a renaming of symbols and code ids
   ([static_renaming]) on a state is [relabel_state]. This file defines the
   action on a stack and on the result of a step of that machine.

   A step from the relabelled state under the relabelled stack gives the
   relabelled result of the step from the state under the stack. For any
   fuel, running the relabelled state under the relabelled stack gives the
   relabelled result of the original run with that fuel. A state has a
   behaviour under a stack exactly when the relabelled state has the
   relabelled behaviour under the relabelled stack. The action leaves the
   stack that a unit starts with as it is. For a renaming of variables and
   continuations, the step, the run and the behaviours are stated by
   [stack_step_equivariant_statement] and the two statements after it.
   The proofs are in FlambdaStaticNamesStackProofs.v. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaContainerTypesSpec
  FlambdaSemanticsSpec FlambdaNominalSpec FlambdaStaticNamesSpec
  FlambdaTrapSpec.
Import ListNotations.

(* ======================================================================== *)
(* The action on a stack                                                    *)
(* ======================================================================== *)

(* Relabelling a stack entry relabels its continuation values and its
   values, and keeps its continuations and arities. *)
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

(* Relabelling a result relabels the state and the stack of a step, and the
   values and the heap of an exit; it keeps the continuation of an exit. *)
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

(* A step of the relabelled state under the relabelled stack is the step of
   the state under the stack, relabelled. *)
Definition stack_step_relabelled_statement : Prop :=
  ∀ (r : static_renaming) (s : state) (st : stack),
    stack_step (relabel_state r s) (relabel_stack r st)
    = relabel_stack_result r (stack_step s st).

(* A run of at most [fuel] steps from the relabelled state under the
   relabelled stack gives the relabelled result of the run with the same
   fuel from the state under the stack. *)
Definition stack_run_relabelled_statement : Prop :=
  ∀ (r : static_renaming) (fuel : nat) (s : state) (st : stack),
    stack_run fuel (relabel_state r s) (relabel_stack r st)
    = relabel_stack_result r (stack_run fuel s st).

(* A state has the behaviour [b] under a stack exactly when the relabelled
   state has the relabelled [b] under the relabelled stack. *)
Definition stack_behaves_relabelled_statement : Prop :=
  ∀ (r : static_renaming) (s : state) (st : stack) (b : behaviour),
    stack_behaves (relabel_state r s) (relabel_stack r st)
      (relabel_behaviour r b)
    <-> stack_behaves s st b.

(* The stack that a unit starts with holds no symbol and no code id, so
   the action leaves it as it is. *)
Definition initial_stack_relabelled_statement : Prop :=
  ∀ (r : static_renaming) (unit_exn : continuation),
    relabel_stack r (initial_stack unit_exn) = initial_stack unit_exn.
