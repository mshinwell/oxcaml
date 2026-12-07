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


(* For any choice of Simplify starts, [ok] in [record_states starts] means
   that [list_of_record] reaches the state from those starts. At such a
   state, [held] means that each opaque part of the value has been reached
   there (SimplifyTextCallsSpec.v and SimplifyReachedSpec.v). README.md
   explains readings. SimplifyHeldLawsRecordProofs.v proves these laws
   using SimplifyHeldLawsSpec.v:
   - [contents_held_statement], [pair_contents_held_statement]: the numbers
     in a held set, or the pairs in a held set of pairs, are held. Both
     assume [state_laws] (SimplifyStateLawsSpec.v). The first uses
     [contents_by_elements]; the second uses [pair_contents_by_elements].
   - [known_set_held_statement]: if [T.Known_result v] is held, its
     argument [v] is held ([decl_values]).
   - [naked_immediate_held_statement]: [K.naked_immediate] is held at every
     state with [ok].
   - [exactly_held_statement]: [e] is held where [CTR.Exactly e], a possible
     result of the comparison of tagged immediates, is held ([text_values]).
   - [fuel_held_statement]: every fuel of the monad is held at every state
     with [ok] ([Fuel_values], SimplifyCallSites.v).
   This file follows no file of the compiler. *)

From Simplify Require Import Port_monad Kit_laws.
Require Simplify.Simplify_binary_primitive.
From Simplify.decl Require Flambda2_types Flambda_kind Int_ids Simple.
From SimplifyAgainstModel Require Import FlambdaPortIntArithInvalidSpec
  SimplifyReadingsSpec SimplifyCodesSpec SimplifyCodesDecl
  SimplifyStatesSpec SimplifyReachedSpec SimplifyTextCallsSpec
  SimplifyStateLawsSpec.

(* Under [state_laws], at a state [s] with [ok], the numbers that the reading
   [Rs s] gives as the contents of a set held at [s] are held at [s]. *)
Definition contents_held_statement : Prop :=
  forall (starts : run_start -> Prop) (Rs : ocaml_state -> readings)
    (tc : table_view Simplify.decl.Simple.t
            Simplify.decl.Int_ids.Const.Descr.t)
    (cr : Simplify.decl.Int_ids.Const.Descr.t -> FlambdaIdentifiers.const ->
          Prop)
    (N : Type) (tn : table_view Simplify.decl.Simple.t N)
    (nr : N -> FlambdaIdentifiers.variable -> Prop)
    (s : ocaml_state) (nums : Num.Set_.t) (c : Num.t),
    state_laws (record_states starts) Rs tc cr tn nr T.alias_type_of ->
    ok (record_states starts) s -> held (record_states starts) s nums ->
    In c (contents_of (Rs s) nums) -> held (record_states starts) s c.

(* The same holds for a set of pairs of numbers. *)
Definition pair_contents_held_statement : Prop :=
  forall (starts : run_start -> Prop) (Rs : ocaml_state -> readings)
    (tc : table_view Simplify.decl.Simple.t
            Simplify.decl.Int_ids.Const.Descr.t)
    (cr : Simplify.decl.Int_ids.Const.Descr.t -> FlambdaIdentifiers.const ->
          Prop)
    (N : Type) (tn : table_view Simplify.decl.Simple.t N)
    (nr : N -> FlambdaIdentifiers.variable -> Prop)
    (s : ocaml_state) (ps : Num.Pair.Set_.t) (p : Num.t * Num.t),
    state_laws (record_states starts) Rs tc cr tn nr T.alias_type_of ->
    ok (record_states starts) s -> held (record_states starts) s ps ->
    In p (pair_contents_of (Rs s) ps) -> held (record_states starts) s p.

(* Where [T.Known_result nums] is held at a state with [ok], [nums] is held
   there. *)
Definition known_set_held_statement : Prop :=
  forall (starts : run_start -> Prop) (a : dcode) (s : ocaml_state)
    (nums : dEl a),
    ok (record_states starts) s ->
    held (record_states starts) s (T.Known_result nums) ->
    held (record_states starts) s nums.

(* The declared kind of naked immediates is held at every state with
   [ok]. *)
Definition naked_immediate_held_statement : Prop :=
  forall (starts : run_start -> Prop) (s : ocaml_state),
    ok (record_states starts) s ->
    held (record_states starts) s
      Simplify.decl.Flambda_kind.naked_immediate.

(* Where [CTR.Exactly e] is held at a state with [ok], [e] is held
   there. *)
Definition exactly_held_statement : Prop :=
  forall (starts : run_start -> Prop) (s : ocaml_state)
    (e : CT.Result.t),
    ok (record_states starts) s ->
    held (record_states starts) s
      (CTR.Exactly e) ->
    held (record_states starts) s e.

(* A fuel is held at every state with [ok]. *)
Definition fuel_held_statement : Prop :=
  forall (starts : run_start -> Prop) (s : ocaml_state) (f : fuel),
    ok (record_states starts) s -> held (record_states starts) s f.
