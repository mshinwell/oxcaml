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

(* [arg_kind_mismatch] OF THE TEXT OF SIMPLIFY ANSWERS BY THE TESTS OF
   THE KINDS: one statement of the function [arg_kind_mismatch] of
   Simplify_primitive.v (131 to 150), beside the OCaml original,
   simplify/simplify_primitive.ml 83 to 98. [simplify_primitive] calls
   it on the type of each argument with the kind that the primitive
   takes.

   REACH: reach not shown. The four premises are claims (three contracts
   and one group), which no run decides, and no count of the calls of
   [arg_kind_mismatch] in runs of Simplify on a term is recorded; the runs
   of the paragraph BOTH ANSWERS HAPPEN below are of a copy of the text, on
   lists built by hand.

   WHAT THE TEXT DOES. A reference starts false ([mk_ref false], OCaml's
   [ref false]). [List.iter] walks the list. On each element it asks the
   kind of the type ([T.kind]) and tests it against the kind that is
   taken ([K.equal]). Where the two differ: under
   [Flambda_features.kind_checks ()] it stops with a fatal error; else it
   sets the reference true. At the end it reads the reference.

   WHAT IT SAYS, by what an answer means: if the function answers that a
   kind differs, then for some element of the list a run of the test of
   its kind returned that the two kinds differ; if it answers that none
   differs, then for every element a run of the test returned that the
   two are equal. A run that returns is [returned]: with some fuel, from
   some state. THE CONCLUSION IS, WORD FOR WORD, THE FIELD
   [mismatch_answer] that a statement of [simplify_primitive] at a
   binary primitive assumed while the kit had no law for a reference and
   for [List.iter]; the theorem of this file proves it.

   WHAT IT DOES NOT SAY: that the function returns (it does not where the
   checks are on and a kind differs); for which element the kinds
   differ; anything of a run that raises or is out of fuel. Of each test
   it says that SOME run returned that answer: the proof finds that run
   in the run of the function, and the statement keeps no more of it.

   BOTH ANSWERS HAPPEN. A test outside this tree ran the OCaml extracted
   from this text (a copy of it, compiled against the compiler's [T], [K]
   and [P]: the compiler's own function is not exported) on 1364 lists
   of 0 to 4 elements. With the checks of kinds off, 4092 calls (each
   list with 3 primitives) all returned: true in 3819, exactly where a
   kind of the list differs, and false in 273, exactly where none does.
   With the checks on, 1364 calls: false in 91, and in the 1273 others,
   exactly where a kind differs, a fatal error.

   THE PREMISES. SIX CLAIMS, NONE PROVED HERE: three contracts and the
   three fields of one group, as four premises of the statement.
   - Three contracts of contracts/: [mk_ref_holds] and [set_holds]
     (contracts/Port_monad.v: a read of a reference after [ref x] or
     after [r := x] returns [x]) and [iter_is_its_text]
     (contracts/List.v: [List.iter] runs as the text of [iter] of the
     standard library of this tree). The head of contracts/Port_monad.v
     says why the two of references can hold together; Rocq does not
     check it.
   - ONE NEW GROUP OF CLAIMS, [writes_no_reference], 3 fields, below:
     each of the three declared calls of a test KEEPS WHAT EVERY
     REFERENCE HOLDS ([keeps_references]): a property of what is held
     after the call, not of its writes (a write of the value held, or a
     write undone before the call ends, is not excluded); the name of
     the group says no more than that. EACH FIELD IS
     ASSUMED, NOT PROVED; each has one line of what it says and one line
     of evidence that begins ASSUMED, and the lines are under
     middle_end/flambda2/ or driver/ of the tree of this commit. WHY IT
     IS NEEDED: the answer is in a reference, and the contracts of
     references say nothing of what a call that is not [:=] does to it.
     The group asks more than the proof uses (every reference, and
     not the one of the function only): the function's reference is new,
     and no contract says that it is not one that the call can reach.
   NOTHING IS ASSUMED OF THE FATAL ERROR: it never returns (Kit_laws.v,
   [fatal_errorf_args_never_returns]).

   The proof is in SimplifyArgKindMismatchProofs.v. This file follows no
   file of the compiler: it names the functions of the Rocq text of
   Simplify, and writes out none of them. *)

From Stdlib Require Import ZArith List.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.Simplify_primitive.
From SimplifyPort.contracts Require List Port_monad.
From SimplifyPort.decl Require Flambda2_types Flambda_features
  Flambda_kind Flambda_primitive.
From SimplifyPortAgainstModel Require Import FlambdaPortIntArithInvalidSpec.
Import ListNotations.

(* ======================================================================== *)
(* 1. A test of a kind                                                      *)
(* ======================================================================== *)

(* A call returned the value IN SOME RUN: with some fuel, from some
   state. *)
Definition returned {A : Type} (m : M A) (a : A) : Prop :=
  exists (n : nat) (s s' : ocaml_state),
    SimplifyPort.Port_monad.run m n s = Returned a s'.

(* THE TEST OF ONE ARGUMENT: [T.kind] of its type returned a kind, and
   [K.equal] of that kind and of the kind that the primitive takes
   returned [same]. *)
Definition kind_tested (ty : T.t) (expected : K.t) (same : bool) : Prop :=
  exists k : K.t, returned (T.kind ty) k /\ returned (K.equal k expected) same.

(* ======================================================================== *)
(* 2. The calls of a test keep what every reference holds                    *)
(* ======================================================================== *)

(* THE THREE FIELDS ARE ABOUT THE COMPILER: each says that a declared
   function keeps what every reference holds ([keeps_references],
   contracts/Port_monad.v): from every state in which a reference holds a
   value, a run that returns or raises ends in a state in which it holds
   that value. It is not said that the function makes no write. *)
Record writes_no_reference : Prop := {
  (* [T.kind] keeps what every reference holds. *)
  (* ASSUMED. Read: types/grammar/type_grammar.ml 3851 to 3867 ([kind]
     is a match on the type that returns a constant kind of each case).
     Tested: a test outside this tree held eleven references (seven
     flags of the compiler, among them the two that [kind_checks] reads,
     and four of its own) and ran [T.kind] on 36 types, in three states
     of the flag of the checks: after each of the 108 calls each
     reference holds the same value; the control (a function that writes
     one of them) is seen 4 of 4. THE TEST SEES NO REFERENCE THAT IT
     DOES NOT HOLD, and no write of the same value. *)
  kind_keeps :
    forall ty : T.t,
      SimplifyPort.contracts.Port_monad.keeps_references (T.kind ty);
  (* [K.equal] keeps what every reference holds. *)
  (* ASSUMED. Read: kinds/flambda_kind.ml 98 to 103 ([equal] is that
     [Stdlib.compare] of the two kinds answers 0). Tested: the same
     test, on the 15 kinds each with each, in the three states: 675
     calls, each reference holds the same value after each. *)
  equal_keeps :
    forall k1 k2 : K.t,
      SimplifyPort.contracts.Port_monad.keeps_references (K.equal k1 k2);
  (* [Flambda_features.kind_checks ()] keeps what every reference
     holds. *)
  (* ASSUMED. Read: ui/flambda_features.ml 21 to 26 and 158 to 159 (it
     reads [Oxcaml_flags.Flambda2.kind_checks], and where that is
     [Default] reads [Oxcaml_flags.opt_level]) and driver/oxcaml_flags.ml
     183 to 189 and 299 to 300 (the defaults are a match on the level).
     Tested: the same test, 300 calls in the three states (it answers
     false, false and true in them): each reference holds the same value
     after each. *)
  kind_checks_keeps :
    SimplifyPort.contracts.Port_monad.keeps_references
      (SimplifyPort.decl.Flambda_features.kind_checks tt)
}.

(* ======================================================================== *)
(* 3. The statement                                                         *)
(* ======================================================================== *)

(* UNDER THE THREE CONTRACTS AND THE GROUP: if [arg_kind_mismatch]
   answers that a kind differs, then for some element of the list a run
   of the test of its kind returned that the two kinds differ; if it
   answers that none differs, then for every element of the list a run
   of the test returned that the two kinds are equal. *)
Definition arg_kind_mismatch_answer_statement : Prop :=
  SimplifyPort.contracts.Port_monad.mk_ref_holds ->
  SimplifyPort.contracts.Port_monad.set_holds ->
  SimplifyPort.contracts.List.iter_is_its_text ->
  writes_no_reference ->
  forall (prim : P.t) (tests : list (T.t * K.t)),
    if_returns (SimplifyPort.Simplify_primitive.arg_kind_mismatch prim tests)
      (fun mismatch =>
         if mismatch
         then
           Exists (fun test => kind_tested (fst test) (snd test) false)
             tests
         else
           Forall (fun test => kind_tested (fst test) (snd test) true)
             tests).
