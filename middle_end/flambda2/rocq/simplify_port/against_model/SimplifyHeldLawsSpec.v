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


(* THE LAWS OF [held] OWED, PROVED of the set
   reached by any list from any seed, and so of the states of record.
   Each takes a call of the list and gives that a value is held:
   - AN ANSWER THAT IS A RETURN AT THE SAME STATE: where a call of the
     list, on an input held at a state with [ok], returns a value at
     that same state, the value is held there ([held_of_returns_same]).
     Where the text says that a declared call runs as [ret] of a value
     (a field of the text's record, say), this gives the value held.
   - A PLAIN RETURN: a call of the list that is [ret] of a function of
     its input takes an input held to the answer held
     ([held_of_ret_call]): the made side of a constructor, a record
     made, a projection.
   - A CONSTRUCTOR TAKEN APART: with the entry that answers [Some] of
     the arguments of a constructor, a value held made by it has its
     arguments held ([held_of_inverse]); one line for every
     constructor of [decl_values] and [text_values].
   - A DECLARED CONSTANT, a call on [tt] of the list, is held at every
     state with [ok] ([held_of_constant]).
   - THE PARTS THAT A READING GIVES OF A HELD VALUE: where a reading
     [R] gives, at a state, the list that a call of the list answers at
     that state on the value, every element of the list is held
     ([held_parts_by_call]); with [held_in_list], that an element of a
     list held is held (by computation, of any record of states). The
     claim that the reading
     is what the call answers is ASSUMED, a law of the group of laws
     (SimplifyStateLawsSpec.v: the contents of a set of numbers are
     what [Set_.elements] answers).
   A premise that asks a declared call that takes a function asks it
   AT THE LIST'S ENTRY, with the functions that the text gives it. Each
   law is at the codes of the call ([mk_call_at]): a use gives the entry
   of the list, whose codes are found from its types.

   This file follows no file of the compiler. *)

From Stdlib Require Import List.
From SimplifyPort Require Import Port_monad Kit_laws.
From SimplifyPortAgainstModel Require Import SimplifyMachineSpec
  SimplifyCodesSpec SimplifyCodesDecl SimplifyStatesSpec SimplifyReachedSpec.

(* Of any list, any starts and any seed: where a call of the list, on an
   input held at a state with [ok], returns a value at that same state,
   the value is held there. *)
Definition held_of_returns_same_statement : Prop :=
  forall (calls : call -> Prop) (start : ocaml_state -> Prop)
    (seed : forall o : docode, ocaml_state -> dEl_oc o -> Prop)
    (c : call) (x : dEl (call_in c)) (n : nat) (s : ocaml_state)
    (v : dEl (call_out c)),
    calls c -> ok (reached_states calls start seed) s ->
    held (reached_states calls start seed) s x ->
    run (call_run c x) n s = Returned v s ->
    held (reached_states calls start seed) s v.

(* A call of the list that is [ret] of a function of its input takes an
   input held at a state with [ok] to an answer held there. *)
Definition held_of_ret_call_statement : Prop :=
  forall (calls : call -> Prop) (start : ocaml_state -> Prop)
    (seed : forall o : docode, ocaml_state -> dEl_oc o -> Prop)
    (ca cb : dcode) (f : dEl ca -> dEl cb) (x : dEl ca) (s : ocaml_state),
    calls (mk_call_at ca cb (fun p => ret (f p))) ->
    ok (reached_states calls start seed) s ->
    held (reached_states calls start seed) s x ->
    held (reached_states calls start seed) s (f x).

(* Where the list has the call that answers [Some] of the arguments of a
   constructor, the arguments of a value held at a state with [ok] that
   the constructor made are held there. *)
Definition held_of_inverse_statement : Prop :=
  forall (calls : call -> Prop) (start : ocaml_state -> Prop)
    (seed : forall o : docode, ocaml_state -> dEl_oc o -> Prop)
    (ca cb : dcode) (g : dEl ca -> option (dEl cb)) (r : dEl ca)
    (v : dEl cb) (s : ocaml_state),
    calls (mk_call_at ca (c_option cb) (fun p => ret (g p))) ->
    ok (reached_states calls start seed) s ->
    held (reached_states calls start seed) s r -> g r = Some v ->
    held (reached_states calls start seed) s v.

(* A value that a call of the list on [tt] answers at once (a declared
   constant) is held at every state with [ok]. *)
Definition held_of_constant_statement : Prop :=
  forall (calls : call -> Prop) (start : ocaml_state -> Prop)
    (seed : forall o : docode, ocaml_state -> dEl_oc o -> Prop)
    (cb : dcode) (k : dEl cb) (s : ocaml_state),
    calls (mk_call_at c_unit cb (fun _ => ret k)) ->
    ok (reached_states calls start seed) s ->
    held (reached_states calls start seed) s k.

(* Of any record of states: an element of a list held at a state is held
   there (by computation). *)
Definition held_in_list_statement : Prop :=
  forall (St : states) (ca : dcode) (s : ocaml_state) (l : list (dEl ca))
    (a : dEl ca),
    held St s l -> In a l -> held St s a.

(* Where a call of the list, on an input held at a state with [ok],
   answers there the list that a reading [R] gives, every element of
   that list is held there. *)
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
