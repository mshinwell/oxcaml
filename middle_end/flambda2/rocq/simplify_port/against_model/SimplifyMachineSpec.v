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


(* A MACHINE: a type of states, a type of computations and a run of a
   computation, at a fuel, from a state, to a result over those states
   ([machine]); what holds of the end of a run ([gwp]); the state in
   which a run ends ([gends_in]); a computation that runs as another
   through a reading ([gruns_as_text], the one form of a claim of text
   over a machine, and [gruns_as_value] where the text returns a
   value); and the machine of Simplify's Rocq
   text ([port_machine]: the state [ocaml_state], the computations [M],
   the run of Port_monad.v), whose [gwp] is [wp] ([port_wp], proved in
   SimplifyMachineProofs.v). The states of a run, what is held, and the
   set reached over a machine are in SimplifyCodesSpec.v, over codes.

   This file follows no file of the compiler. *)

From SimplifyPort Require Import Port_monad Kit_laws.

(* ======================================================================== *)
(* 1. The machine                                                           *)
(* ======================================================================== *)

(* How a run ends, over the states [S]. *)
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

(* What holds of the end of a run. *)
Definition gwp (MC : machine) {A : Type} (m : m_comp MC A)
    (Q : A -> m_state MC -> Prop) (E : exn -> m_state MC -> Prop)
    (n : nat) (s : m_state MC) : Prop :=
  match m_run MC A m n s with
  | GReturned a s' => Q a s'
  | GRaised e s' => E e s'
  | GOut_of_fuel => True
  end.

(* The state in which a run ends, where it returns or raises. *)
Definition gends_in {S A : Type} (r : gresult S A) (s' : S) : Prop :=
  match r with
  | GReturned _ s1 => s1 = s'
  | GRaised _ s1 => s1 = s'
  | GOut_of_fuel => False
  end.

(* What holds of the end of a run holds of what it implies. *)
Definition gwp_weaken_statement : Prop :=
  forall (MC : machine) (A : Type) (m : m_comp MC A)
    (Q Q' : A -> m_state MC -> Prop) (E E' : exn -> m_state MC -> Prop)
    (n : nat) (s : m_state MC),
    gwp MC m Q E n s ->
    (forall (a : A) (s' : m_state MC), Q a s' -> Q' a s') ->
    (forall (e : exn) (s' : m_state MC), E e s' -> E' e s') ->
    gwp MC m Q' E' n s.

(* What a run ends in, with the answer read by [read]. *)
Definition gresult_map {S A C : Type} (read : A -> C) (r : gresult S A)
    : gresult S C :=
  match r with
  | GReturned a s => GReturned (read a) s
  | GRaised e s => GRaised e s
  | GOut_of_fuel => GOut_of_fuel
  end.

(* A COMPUTATION RUNS AS ANOTHER THROUGH A READING: at every fuel and
   from every state, the run of [m], with its answer read by [read],
   ends as the run of [text] ends (the form of a claim of text, over a
   machine; at the machine of the text it is [runs_as_text], proved in
   SimplifyRunsAsTextProofs.v). *)
Definition gruns_as_text (MC : machine) {A C : Type} (m : m_comp MC A)
    (read : A -> C) (text : m_comp MC C) : Prop :=
  forall (n : nat) (s : m_state MC),
    gresult_map read (m_run MC A m n s) = m_run MC C text n s.

(* A COMPUTATION RUNS AS A VALUE: at every fuel and from every state, it
   returns [v] at the same state (the form over a machine of a claim of
   text whose text is the return of a value, as a projection's; at the
   machine of the text it is [runs_as_text m (fun a => a) (ret v)]). *)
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
   the machine of the monad, [port_machine]. *)
Definition port_wp_statement : Prop :=
  forall (A : Type) (m : M A) (Q : A -> ocaml_state -> Prop)
    (E : exn -> ocaml_state -> Prop) (n : nat) (s : ocaml_state),
    wp m Q E n s <-> gwp port_machine m Q E n s.
