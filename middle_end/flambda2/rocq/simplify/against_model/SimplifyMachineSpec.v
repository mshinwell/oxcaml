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


(* This file defines machines ([machine]): a type of states, a computation
   type for each result type, and a run of a computation at a fuel from a
   state. Over a machine it defines what holds at the end of a run ([gwp])
   and the state in which a run ends ([gends_in]). It also defines two forms
   of a claim of text. In [gruns_as_text] a computation runs as another once
   [read] is applied to its answer; [gruns_as_value] is the special case
   where a computation returns a value and leaves the state unchanged.

   It then defines the machine of the text, [port_machine], and states that
   its [gwp] is [wp] of Kit_laws.v ([port_wp_statement], proved in
   SimplifyMachineProofs.v).

   README.md explains the terms machine, the machine of the text and claim
   of text. This file follows no file of the compiler. *)

From Simplify Require Import Port_monad Kit_laws.

(* ======================================================================== *)
(* 1. The machine                                                           *)
(* ======================================================================== *)

(* How a run over the states [S] ends. *)
Inductive gresult (S A : Type) : Type :=
| GReturned (a : A) (s : S)
| GRaised (e : exn) (s : S)
| GOut_of_fuel.

Arguments GReturned {S A}.
Arguments GRaised {S A}.
Arguments GOut_of_fuel {S A}.

Record machine : Type := {
  m_state : Type;
  m_comp : Type -> Type;
  m_run : forall A : Type, m_comp A -> nat -> m_state -> gresult m_state A
}.

(* [gwp MC m Q E n s]: if the run of [m] at the fuel [n] from [s] returns,
   [Q] holds of the answer and the state after; if it raises, [E] holds of
   the exception and the state after. *)
Definition gwp (MC : machine) {A : Type} (m : m_comp MC A)
    (Q : A -> m_state MC -> Prop) (E : exn -> m_state MC -> Prop)
    (n : nat) (s : m_state MC) : Prop :=
  match m_run MC A m n s with
  | GReturned a s' => Q a s'
  | GRaised e s' => E e s'
  (* CR-someday mshinwell: [gwp] gives no postcondition when the run is
     out of fuel. *)
  | GOut_of_fuel => True
  end.

(* [gends_in r s']: the run with the result [r] returns or raises in [s']. *)
Definition gends_in {S A : Type} (r : gresult S A) (s' : S) : Prop :=
  match r with
  | GReturned _ s1 => s1 = s'
  | GRaised _ s1 => s1 = s'
  | GOut_of_fuel => False
  end.

(* If [Q] implies [Q'] and [E] implies [E'], then [gwp] with [Q] and [E]
   implies [gwp] with [Q'] and [E']. *)
Definition gwp_weaken_statement : Prop :=
  forall (MC : machine) (A : Type) (m : m_comp MC A)
    (Q Q' : A -> m_state MC -> Prop) (E E' : exn -> m_state MC -> Prop)
    (n : nat) (s : m_state MC),
    gwp MC m Q E n s ->
    (forall (a : A) (s' : m_state MC), Q a s' -> Q' a s') ->
    (forall (e : exn) (s' : m_state MC), E e s' -> E' e s') ->
    gwp MC m Q' E' n s.

(* The result [r] with [read] applied to the answer of a return. *)
Definition gresult_map {S A C : Type} (read : A -> C) (r : gresult S A)
    : gresult S C :=
  match r with
  | GReturned a s => GReturned (read a) s
  | GRaised e s => GRaised e s
  | GOut_of_fuel => GOut_of_fuel
  end.

(* At every fuel and from every state, the run of [m], with [read] applied
   to its answer, ends as the run of [text] ends. SimplifyRunsAsTextProofs.v
   proves that at the machine of the text this is [runs_as_text]. *)
Definition gruns_as_text (MC : machine) {A C : Type} (m : m_comp MC A)
    (read : A -> C) (text : m_comp MC C) : Prop :=
  forall (n : nat) (s : m_state MC),
    gresult_map read (m_run MC A m n s) = m_run MC C text n s.

(* At every fuel and from every state, [m] returns [v] and leaves the state
   unchanged, as a projection does. At the machine of the text it is
   [runs_as_text m (fun a => a) (ret v)]. *)
Definition gruns_as_value (MC : machine) {A : Type} (m : m_comp MC A) (v : A)
    : Prop :=
  forall (n : nat) (s : m_state MC), m_run MC A m n s = GReturned v s.

(* ======================================================================== *)
(* 2. The machine of Simplify's Rocq text                                   *)
(* ======================================================================== *)

Definition port_result {A : Type} (r : result A) : gresult ocaml_state A :=
  match r with
  | Returned a s => GReturned a s
  | Raised e s => GRaised e s
  | Out_of_fuel => GOut_of_fuel
  end.

Definition port_machine : machine :=
  {| m_state := ocaml_state;
     m_comp := M;
     m_run := fun A m n s => port_result (run m n s) |}.

(* The weakest precondition [wp] of a computation of the monad is [gwp] at
   [port_machine]. *)
Definition port_wp_statement : Prop :=
  forall (A : Type) (m : M A) (Q : A -> ocaml_state -> Prop)
    (E : exn -> ocaml_state -> Prop) (n : nat) (s : ocaml_state),
    wp m Q E n s <-> gwp port_machine m Q E n s.
