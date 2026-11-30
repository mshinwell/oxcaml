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


(* THE READING OF A NAME AT A STATE, over a machine (of any names of
   opaque types) and over [M]. A NAME of the compiler (an identifier of
   a table: a variable, a
   symbol, a continuation, a simple) READS AT A STATE as a name of the
   model through the description that the table of the state gives it
   ([greads_at] of a view [t] and a reading of descriptions [nr]; over
   [M], [reads_at]). Its laws:
   - A NAME READ IS READ THE SAME LATER, where the view follows the
     states ([gname_reads_follow], proved from [gview_follows]; over
     [M], [reads_at_stays], SimplifyStatesSpec.v). A group that took a field
     "a name held reads the same later" takes the view and this
     theorem instead.
   - ONE IDENTIFIER FOR A NAME ([gnames_one], over [M] [names_one]):
     two identifiers of the table that read as one name, at one state,
     are one. ASSUMED, a law of the group of laws
     (SimplifyStateLawsSpec.v); meant: a table of int_ids.ml finds a
     description by its contents, so it gives one description one
     identifier; [nr] reads the compilation unit and the stamp as part
     of the name, so that the entries of another unit, which the table
     holds from the start (a count outside this tree, on the .fl units of the
     tests), read as names of their own unit.
   - A NEW IDENTIFIER READS AS A NAME THAT NO VALUE READ BEFORE HAS:
     where an identifier is new at a state, has at a later state a
     description that reads as a name, a value read at the state
     before as a name does not read as that one
     ([gname_new_unread], proved from the two laws above; over [M],
     [name_new_unread]). Nothing is assumed of the unit of the entries
     that the table holds: a symbol of another unit is allowed.

   This file follows no file of the compiler. *)

From SimplifyPort Require Import Port_monad Kit_laws.
From SimplifyPortAgainstModel Require Import SimplifyMachineSpec
  SimplifyCodesSpec SimplifyStatesSpec.

(* One identifier for a name, at every state with [ok]. *)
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

(* Over any machine: through a view of a table that follows the states, what
   an identifier reads as at a state, it reads as at every state that stays
   after it. *)
Definition gname_reads_follow_statement : Prop :=
  forall (O : Type) (El_o : O -> Type) (O1 : Type)
    (El_o1 : O1 -> Type -> Type) (MC : machine)
    (St : @gstates O El_o O1 El_o1 MC) (Id D Mo : Type)
    (t : gtable_view MC Id D) (nr : D -> Mo -> Prop) (s s' : m_state MC)
    (i : Id) (x : Mo),
    gview_follows St t -> gstays St s s' ->
    greads_at t nr s i x -> greads_at t nr s' i x.

(* Over any machine: through a view that follows the states and names one
   value by one identifier, what an identifier new at a state reads as at a
   state with [ok] after it is what no identifier reads as at the first
   state. *)
Definition gname_new_unread_statement : Prop :=
  forall (O : Type) (El_o : O -> Type) (O1 : Type)
    (El_o1 : O1 -> Type -> Type) (MC : machine)
    (St : @gstates O El_o O1 El_o1 MC) (Id D Mo : Type)
    (t : gtable_view MC Id D) (nr : D -> Mo -> Prop) (s s' : m_state MC)
    (i v : Id) (x y : Mo),
    gview_follows St t -> gnames_one St t nr ->
    gstays St s s' -> gok St s' -> gnew_at t s i -> greads_at t nr s' i x ->
    greads_at t nr s v y -> y <> x.

(* The same over the states of the monad. *)
Definition name_new_unread_statement : Prop :=
  forall (St : states) (Id D Mo : Type) (t : table_view Id D)
    (nr : D -> Mo -> Prop) (s s' : ocaml_state) (i v : Id) (x y : Mo),
    view_follows St t -> names_one St t nr ->
    stays St s s' -> ok St s' -> new_at t s i -> reads_at t nr s' i x ->
    reads_at t nr s v y -> y <> x.
