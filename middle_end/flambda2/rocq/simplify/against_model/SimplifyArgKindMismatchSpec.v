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

(* The theorem here, proved in SimplifyArgKindMismatchProofs.v, is about
   [arg_kind_mismatch] (Simplify_primitive.v lines 131 to 150, which follow
   simplify/simplify_primitive.ml lines 83 to 98). [simplify_primitive]
   calls it with the type of each argument and the kind that the primitive
   takes there. README.md explains the terms contract and Rocq text of
   Simplify.

   The function makes a reference that holds false and walks the list with
   [List.iter]. For each element it takes the kind of the type with
   [T.kind] and compares it with the expected kind by [K.equal]. Where the
   two differ, it stops with a fatal error if
   [Flambda_features.kind_checks ()] is true, and otherwise sets the
   reference to true. At the end it returns the value of the reference.

   If the function returns true, some pair of the list satisfies
   [kind_tested] with [false]; if it returns false, every pair satisfies
   [kind_tested] with [true].

   The theorem assumes three contracts. By [mk_ref_holds] and [set_holds]
   (contracts/Port_monad.v), a read of a reference after [ref x] or after
   [r := x] returns [x]. By [iter_is_its_text] (contracts/List.v),
   [List.iter] runs as the text of [iter]. It assumes the group
   [writes_no_reference] below, whose fields are unproved claims about the
   compiler. Nothing is assumed of the fatal error, which never returns
   ([fatal_errorf_args_never_returns], Kit_laws.v). *)

From Stdlib Require Import ZArith List.
From Simplify Require Import Port_monad Kit_laws.
Require Simplify.Simplify_primitive.
From Simplify.contracts Require List Port_monad.
From Simplify.decl Require Flambda2_types Flambda_features
  Flambda_kind Flambda_primitive.
From SimplifyAgainstModel Require Import FlambdaPortIntArithInvalidSpec.
Import ListNotations.

(* ======================================================================== *)
(* 1. A test of a kind                                                      *)
(* ======================================================================== *)

(* [m] returns [a] in some run: at some fuel, from some state. *)
Definition returned {A : Type} (m : M A) (a : A) : Prop :=
  exists (n : nat) (s s' : ocaml_state),
    Simplify.Port_monad.run m n s = Returned a s'.

(* The test of one argument: in some run [T.kind] of its type returns a
   kind [k], and in some run [K.equal] of [k] and the expected kind returns
   [same]. *)
Definition kind_tested (ty : T.t) (expected : K.t) (same : bool) : Prop :=
  exists k : K.t, returned (T.kind ty) k /\ returned (K.equal k expected) same.

(* ======================================================================== *)
(* 2. The calls of a test keep what every reference holds                   *)
(* ======================================================================== *)

(* Each field assumes that a declared call of the test keeps what every
   reference holds ([keeps_references], contracts/Port_monad.v): where a run
   of the call returns or raises, each reference holds what it held before. *)
Record writes_no_reference : Prop := {
  (* [T.kind] keeps what every reference holds. Evidence:
     types/grammar/type_grammar.ml lines 3851 to 3867, where [kind] is a
     match on the type that returns a constant kind in each case. *)
  kind_keeps :
    forall ty : T.t,
      Simplify.contracts.Port_monad.keeps_references (T.kind ty);
  (* [K.equal] keeps what every reference holds. Evidence:
     kinds/flambda_kind.ml lines 98 to 103, where [equal] tests whether
     [Stdlib.compare] of the two kinds is 0. *)
  equal_keeps :
    forall k1 k2 : K.t,
      Simplify.contracts.Port_monad.keeps_references (K.equal k1 k2);
  (* [Flambda_features.kind_checks ()] keeps what every reference holds.
     Evidence: in ui/flambda_features.ml lines 21 to 26 and 158 to 159, it
     fetches [Oxcaml_flags.Flambda2.kind_checks], and [Oxcaml_flags.opt_level]
     if that is [Default]. In driver/oxcaml_flags.ml lines 183 to 189 and
     299 to 300, the defaults are a match on the level. *)
  kind_checks_keeps :
    Simplify.contracts.Port_monad.keeps_references
      (Simplify.decl.Flambda_features.kind_checks tt)
}.

(* ======================================================================== *)
(* 3. The statement                                                         *)
(* ======================================================================== *)

Definition arg_kind_mismatch_answer_statement : Prop :=
  Simplify.contracts.Port_monad.mk_ref_holds ->
  Simplify.contracts.Port_monad.set_holds ->
  Simplify.contracts.List.iter_is_its_text ->
  writes_no_reference ->
  forall (prim : P.t) (tests : list (T.t * K.t)),
    if_returns (Simplify.Simplify_primitive.arg_kind_mismatch prim tests)
      (fun mismatch =>
         if mismatch
         then
           Exists (fun test => kind_tested (fst test) (snd test) false)
             tests
         else
           Forall (fun test => kind_tested (fst test) (snd test) true)
             tests).
