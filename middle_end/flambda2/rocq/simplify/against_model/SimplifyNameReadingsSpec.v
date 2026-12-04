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


(* Readings of names through the tables of a state, over a machine and over
   [M]. README.md explains the terms over a machine, [ok] and comes after. An
   identifier of a table (a variable, symbol, continuation or simple) has the
   reading [x], a name of the model, at a state when its entry in the view
   [t] of the table at that state is a description that [nr] relates to [x]
   ([greads_at], SimplifyCodesSpec.v; over [M], [reads_at]). The view follows
   the states ([gview_follows]) when the table keeps its entries at every
   state that comes after. Then an identifier keeps its reading at later
   states ([gname_reads_follow_statement]). Suppose that at each state with
   [ok], at most one identifier has any given reading ([gnames_one]). If an
   identifier has no entry at one state and has the reading [x] at a later
   state with [ok], no identifier has the reading [x] at the first state
   ([gname_new_unread_statement]). [state_laws] (SimplifyStateLawsSpec.v)
   assumes [names_one] of the table of names: a table of int_ids.ml finds a
   description by its contents. This file follows no file of the compiler. *)

From Simplify Require Import Port_monad Kit_laws.
From SimplifyAgainstModel Require Import SimplifyMachineSpec
  SimplifyCodesSpec SimplifyStatesSpec.

(* At each state with [ok], at most one identifier has any given reading. *)
Definition gnames_one {O : Type} {El_o : O -> Type} {O1 : Type}
    {El_o1 : O1 -> Type -> Type} {MC : machine}
    (St : @gstates O El_o O1 El_o1 MC) {Id D Mo : Type}
    (t : gtable_view MC Id D) (nr : D -> Mo -> Prop) : Prop :=
  forall (s : m_state MC) (i1 i2 : Id) (x : Mo),
    gok St s -> greads_at t nr s i1 x -> greads_at t nr s i2 x -> i1 = i2.

Definition names_one (St : states) {Id D Mo : Type} (t : table_view Id D)
    (nr : D -> Mo -> Prop) : Prop :=
  forall (s : ocaml_state) (i1 i2 : Id) (x : Mo),
    ok St s -> reads_at t nr s i1 x -> reads_at t nr s i2 x -> i1 = i2.

(* Over any machine: where the view [t] follows the states, an identifier
   that has the reading [x] at [s] has it at every state [s'] that comes
   after [s]. *)
Definition gname_reads_follow_statement : Prop :=
  forall (O : Type) (El_o : O -> Type) (O1 : Type)
    (El_o1 : O1 -> Type -> Type) (MC : machine)
    (St : @gstates O El_o O1 El_o1 MC) (Id D Mo : Type)
    (t : gtable_view MC Id D) (nr : D -> Mo -> Prop) (s s' : m_state MC)
    (i : Id) (x : Mo),
    gview_follows St t -> gstays St s s' ->
    greads_at t nr s i x -> greads_at t nr s' i x.

(* Over any machine: where [t] follows the states and [gnames_one] holds, if
   [i] is new at [s] and has the reading [x] at a state [s'] with [ok] that
   comes after [s], then no identifier has the reading [x] at [s]. *)
Definition gname_new_unread_statement : Prop :=
  forall (O : Type) (El_o : O -> Type) (O1 : Type)
    (El_o1 : O1 -> Type -> Type) (MC : machine)
    (St : @gstates O El_o O1 El_o1 MC) (Id D Mo : Type)
    (t : gtable_view MC Id D) (nr : D -> Mo -> Prop) (s s' : m_state MC)
    (i v : Id) (x y : Mo),
    gview_follows St t -> gnames_one St t nr ->
    gstays St s s' -> gok St s' -> gnew_at t s i -> greads_at t nr s' i x ->
    greads_at t nr s v y -> y <> x.

(* The same over the states of [M]. *)
Definition name_new_unread_statement : Prop :=
  forall (St : states) (Id D Mo : Type) (t : table_view Id D)
    (nr : D -> Mo -> Prop) (s s' : ocaml_state) (i v : Id) (x y : Mo),
    view_follows St t -> names_one St t nr ->
    stays St s s' -> ok St s' -> new_at t s i -> reads_at t nr s' i x ->
    reads_at t nr s v y -> y <> x.
