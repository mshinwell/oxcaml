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


(* THE OWED LAWS OF [held] AT THE STATES OF RECORD, each from
   a law of SimplifyHeldLawsSpec.v and an entry of the list of record:
   - the numbers of the contents of a set held, and the pairs of a set
     of pairs held, are held ([contents_held], [pair_contents_held]:
     by [held_parts_by_call] at [Set_.elements], with the law of the
     group [contents_by_elements]);
   - the set inside a prover's answer [T.Known_result] held is held
     ([known_set_held]: the inverse of the constructor, in
     [decl_values]);
   - the declared constant [K.naked_immediate] is held at every state
     with [ok] ([naked_immediate_held]);
   - the number inside a possible result [Exactly] of the comparison
     of tagged immediates held is held ([exactly_held]: the inverse of
     the constructor of a type of the text, in [text_values]).
   - a fuel of the monad is held at every state with [ok]
     ([fuel_held]: by induction, its two constructors, made, are calls
     of the list, [Fuel_values] of SimplifyCallSites.v).
   The same one line serves every constructor and every constant of
   the list: [held_of_inverse], [held_of_constant] with [in_values] or
   [in_tvalues].

   This file follows no file of the compiler. *)

From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.Simplify_binary_primitive.
From SimplifyPort.decl Require Flambda2_types Flambda_kind Int_ids Simple.
From SimplifyPortAgainstModel Require Import FlambdaPortIntArithInvalidSpec
  SimplifyReadingsSpec SimplifyCodesSpec SimplifyCodesDecl
  SimplifyStatesSpec SimplifyReachedSpec SimplifyTextCallsSpec
  SimplifyStateLawsSpec.

(* At the states of record, under the laws of the states: an element of what
   the readings of a state give as the contents of a set of numbers held
   there is held there. *)
Definition contents_held_statement : Prop :=
  forall (starts : run_start -> Prop) (Rs : ocaml_state -> readings)
    (tc : table_view SimplifyPort.decl.Simple.t
            SimplifyPort.decl.Int_ids.Const.Descr.t)
    (cr : SimplifyPort.decl.Int_ids.Const.Descr.t -> FlambdaModel.const ->
          Prop)
    (N : Type) (tn : table_view SimplifyPort.decl.Simple.t N)
    (nr : N -> FlambdaModel.variable -> Prop)
    (s : ocaml_state) (nums : Num.Set_.t) (c : Num.t),
    state_laws (record_states starts) Rs tc cr tn nr T.alias_type_of ->
    ok (record_states starts) s -> held (record_states starts) s nums ->
    In c (contents_of (Rs s) nums) -> held (record_states starts) s c.

(* The same of a set of pairs of numbers. *)
Definition pair_contents_held_statement : Prop :=
  forall (starts : run_start -> Prop) (Rs : ocaml_state -> readings)
    (tc : table_view SimplifyPort.decl.Simple.t
            SimplifyPort.decl.Int_ids.Const.Descr.t)
    (cr : SimplifyPort.decl.Int_ids.Const.Descr.t -> FlambdaModel.const ->
          Prop)
    (N : Type) (tn : table_view SimplifyPort.decl.Simple.t N)
    (nr : N -> FlambdaModel.variable -> Prop)
    (s : ocaml_state) (ps : Num.Pair.Set_.t) (p : Num.t * Num.t),
    state_laws (record_states starts) Rs tc cr tn nr T.alias_type_of ->
    ok (record_states starts) s -> held (record_states starts) s ps ->
    In p (pair_contents_of (Rs s) ps) -> held (record_states starts) s p.

(* At the states of record: where [T.Known_result nums], an answer of a
   prover, is held at a state with [ok], [nums] is held there. *)
Definition known_set_held_statement : Prop :=
  forall (starts : run_start -> Prop) (a : dcode) (s : ocaml_state)
    (nums : dEl a),
    ok (record_states starts) s ->
    held (record_states starts) s (T.Known_result nums) ->
    held (record_states starts) s nums.

(* At the states of record: the declared kind of the naked immediates is held
   at every state with [ok]. *)
Definition naked_immediate_held_statement : Prop :=
  forall (starts : run_start -> Prop) (s : ocaml_state),
    ok (record_states starts) s ->
    held (record_states starts) s
      SimplifyPort.decl.Flambda_kind.naked_immediate.

(* At the states of record: where [CTR.Exactly e] is held at a state with
   [ok], [e] is held there. *)
Definition exactly_held_statement : Prop :=
  forall (starts : run_start -> Prop) (s : ocaml_state)
    (e : CT.Result.t),
    ok (record_states starts) s ->
    held (record_states starts) s
      (CTR.Exactly e) ->
    held (record_states starts) s e.

(* At the states of record: a fuel is held at every state with [ok]. *)
Definition fuel_held_statement : Prop :=
  forall (starts : run_start -> Prop) (s : ocaml_state) (f : fuel),
    ok (record_states starts) s -> held (record_states starts) s f.
