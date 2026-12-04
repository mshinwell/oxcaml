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


(* This file states six laws of [held] for the set that a list of declared
   calls [calls] reaches from the states [start] and the seed [seed]
   ([reached_states], SimplifyReachedSpec.v). There [ok] holds of the states
   reached, and at such a state a value is held when every opaque value that
   it carries is reached there. The laws hold for every list, start and seed,
   and so at the states of record ([record_states], SimplifyTextCallsSpec.v).
   README.md explains the term reading. The laws are proved in
   SimplifyHeldLawsProofs.v. Five are about a call of the list on an input
   held at a state with [ok]:
   - [held_of_returns_same_statement]: a value that the call returns at the
     same state is held there.
   - [held_of_ret_call_statement]: for the call [fun p => ret (f p)], [f x]
     is held.
   - [held_of_inverse_statement]: for the call [fun p => ret (g p)], if
     [g r = Some v], [v] is held; such calls take constructors apart.
   - [held_of_constant_statement]: for the call [fun _ => ret k] on [tt],
     [k] is held at every state with [ok].
   - [held_parts_by_call_statement]: if the call returns the list [R s x] at
     the same state [s], every element of it is held. For sets of numbers,
     [contents_by_elements] (SimplifyStateLawsSpec.v) assumes that
     [Set_.elements] returns the list that a reading gives.
   [held_in_list_statement], for every record of states: an element of a
   list held is held. In the list of record, a declared call that takes a
   function is an entry only at the functions that the text gives it. This
   file follows no file of the compiler. *)

From Stdlib Require Import List.
From Simplify Require Import Port_monad Kit_laws.
From SimplifyAgainstModel Require Import SimplifyMachineSpec
  SimplifyCodesSpec SimplifyCodesDecl SimplifyStatesSpec SimplifyReachedSpec.

(* If a call of the list, on an input held at a state [s] with [ok], returns
   a value at [s] itself, the value is held at [s]. *)
Definition held_of_returns_same_statement : Prop :=
  forall (calls : call -> Prop) (start : ocaml_state -> Prop)
    (seed : forall o : docode, ocaml_state -> dEl_oc o -> Prop)
    (c : call) (x : dEl (call_in c)) (n : nat) (s : ocaml_state)
    (v : dEl (call_out c)),
    calls c -> ok (reached_states calls start seed) s ->
    held (reached_states calls start seed) s x ->
    run (call_run c x) n s = Returned v s ->
    held (reached_states calls start seed) s v.

(* If the list has a call that is [ret] of a function [f] of its input, then
   [f x] is held wherever [x] is held at a state with [ok]. *)
Definition held_of_ret_call_statement : Prop :=
  forall (calls : call -> Prop) (start : ocaml_state -> Prop)
    (seed : forall o : docode, ocaml_state -> dEl_oc o -> Prop)
    (ca cb : dcode) (f : dEl ca -> dEl cb) (x : dEl ca) (s : ocaml_state),
    calls (mk_call_at ca cb (fun p => ret (f p))) ->
    ok (reached_states calls start seed) s ->
    held (reached_states calls start seed) s x ->
    held (reached_states calls start seed) s (f x).

(* If the list has the call [fun p => ret (g p)], [r] is held at a state
   with [ok] and [g r = Some v], then [v] is held there. *)
Definition held_of_inverse_statement : Prop :=
  forall (calls : call -> Prop) (start : ocaml_state -> Prop)
    (seed : forall o : docode, ocaml_state -> dEl_oc o -> Prop)
    (ca cb : dcode) (g : dEl ca -> option (dEl cb)) (r : dEl ca)
    (v : dEl cb) (s : ocaml_state),
    calls (mk_call_at ca (c_option cb) (fun p => ret (g p))) ->
    ok (reached_states calls start seed) s ->
    held (reached_states calls start seed) s r -> g r = Some v ->
    held (reached_states calls start seed) s v.

(* A value [k] that a call of the list on [tt] answers at once, a declared
   constant, is held at every state with [ok]. *)
Definition held_of_constant_statement : Prop :=
  forall (calls : call -> Prop) (start : ocaml_state -> Prop)
    (seed : forall o : docode, ocaml_state -> dEl_oc o -> Prop)
    (cb : dcode) (k : dEl cb) (s : ocaml_state),
    calls (mk_call_at c_unit cb (fun _ => ret k)) ->
    ok (reached_states calls start seed) s ->
    held (reached_states calls start seed) s k.

(* For every record of states, an element of a list held at a state is held
   there; this holds by computation. *)
Definition held_in_list_statement : Prop :=
  forall (St : states) (ca : dcode) (s : ocaml_state) (l : list (dEl ca))
    (a : dEl ca),
    held St s l -> In a l -> held St s a.

(* If a call [m] of the list, on an input [x] held at a state [s] with [ok],
   returns at [s] the list [R s x], every element of that list is held at
   [s]. *)
Definition held_parts_by_call_statement : Prop :=
  forall (calls : call -> Prop) (start : ocaml_state -> Prop)
    (seed : forall o : docode, ocaml_state -> dEl_oc o -> Prop)
    (ca cb : dcode) (m : dEl ca -> M (list (dEl cb)))
    (R : ocaml_state -> dEl ca -> list (dEl cb)) (x : dEl ca) (b : dEl cb)
    (s : ocaml_state),
    calls (mk_call_at ca (c_list cb) m) ->
    ok (reached_states calls start seed) s ->
    held (reached_states calls start seed) s x ->
    (exists n : nat, run (m x) n s = Returned (R s x) s) ->
    In b (R s x) ->
    held (reached_states calls start seed) s b.
