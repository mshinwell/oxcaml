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


(* CR mshinwell: list_map2_text transcribes stdlib/list.ml (136-146,
   the function map2 of List; Git blob
   f99dc3f8e3b8374c6376efb1ca2031565b1d1a06), a file under the
   compiler's licence (LGPL-2.1 with the special exception on linking,
   the file LICENSE at the root of this repository). THOSE ELEVEN
   LINES ARE TRANSCRIBED, AND NOTHING ELSE OF THAT FILE. The remainder
   is written for these proofs: the claim and the comments. The head
   above is the MIT head of this folder. For this mixed file, which
   notice should it carry: the donor's head, this one, or both with
   separately scoped notices? *)

(* A CONTRACT OF TEXT: THE DECLARED [ListLabels.map2] RUNS AS ITS TEXT.

   WHAT A CONTRACT OF TEXT IS. A claim that a function which the port
   DECLARES (a name with a type and no body, extracted to the
   compiler's own function) runs as a text that is given: with each
   input, fuel and state, the same end, value and state. It is of the
   run alone: it reads no value in the model and names no reading. IT
   IS ASSUMED WHERE A STATEMENT TAKES IT, AND NOT PROVED; it is in the
   form of [fold_left_map2_text_claim]
   (SimplifyFoldLeftMap2TextSpec.v).

   WHAT IS HERE.
   - [list_map2_text]: THE TEXT. The function of stdlib/list.ml (136
     to 146), TRANSCRIBED in the notation of Simplify's Rocq text (the
     CR above). IT GOES TWO PAIRS AT A TIME. At two empty lists it
     answers the empty list. At two lists of one element each: the
     function given on the two elements, once, and the list of the
     one result. At two lists that have two elements or more each:
     the function given on the element in front of each list, then on
     the element after it of each list, then the text on the two
     rests, and the two results in front of what the rests answered.
     In each other case: the declared [Stdlib.invalid_arg] with the
     string "List.map2". SO, AT A LIST OF ONE ELEMENT AND A LIST OF
     TWO OR MORE, THE FUNCTION GIVEN IS NOT RUN: a text that takes one
     pair at a time would run it once there.
   - [listlabels_map2_text_claim]: THE CLAIM, a Definition and no
     field of a group: a statement that takes it has it as a premise,
     written in the statement.

   WHY IT IS ASKED. The field [listlabels_map2] of the group
   [inline_terms] (SimplifyExprInlineContractsSpec.v) says of each
   element of the answer that it is an answer of the function given,
   in the form of all states: it names no state of a run, and a
   premise that is asked from a state of a run does not go through
   it. With this claim a walk in the form of the states goes through
   the runs of the function given, in their order. The function is
   called by the text of [inline_linearly_used_continuation]
   (Simplify_apply_cont_expr.v 71 to 95;
   simplify/simplify_apply_cont_expr.ml 42 to 62), on the parameters
   of a handler that is inlined and the arguments of the use.

   WHAT THE CLAIM DOES NOT SAY. Nothing of what the function given
   does, and nothing of whether [Stdlib.invalid_arg] returns: those
   are other claims, where a statement takes them.

   WHAT MAY NOT HOLD OF THE COMPILER, as far as it is known. The
   claim says of the extracted function what a reading of its eleven
   lines says. The reading takes two things that no file of this
   folder shows. ONE: [ListLabels.map2] is the function [map2] of
   stdlib/list.ml (stdlib/listLabels.ml includes [List]; the
   interface gives the function given the label [f]). TWO: the
   attribute [tail_mod_cons] of that function changes how the list
   answered is built, and not the order of the runs of the function
   given, nor what is answered or raised. The claim stands or not
   with the extraction of the monad: a function given to the
   compiler's [map2] is an OCaml function of the extracted program,
   and the claim takes its run inside [map2] to be its run in the
   text, in the order of the text.

   TESTED, BY A TEST OUTSIDE THIS TREE, on 2 December 2026, on the
   definition of the text of this file. The function [ListLabels.map2]
   of the standard library of a compiler built from this tree, and
   the OCaml that Rocq extracts from [list_map2_text] (with the monad
   of the identity), were run on the same function given and pair of
   lists, and compared: the end (returned, or raised and what), the
   value and the state (a trace of the calls of the function given,
   in their order, and their number). 2088 inputs on integers and
   strings: 18 functions given (one changes no state, two trace and
   count their calls, ten raise Failure at a given call, three raise
   Invalid_argument "List.map2" at a given call, two raise and change
   no state), on each pair of lengths 0 to 9 and on 16 pairs of
   lengths up to 1001. 116 inputs on booleans and floats. THE TWO
   AGREE ON EACH OF THE 2204. At the 100 pairs of lists of two
   lengths, both raise Invalid_argument "List.map2" after the same
   number of calls of the function given: twice the half of the
   shorter length, rounded down. Four other texts were run as
   controls (one pair at a time; the two pairs of a step in the
   other order; the rest of the lists before the two pairs; the
   lengths compared before a call): each differs from the function
   at some input. NOT SHOWN BY THE TEST: the claim at each fuel and
   state of the model of the run (the extracted OCaml has no fuel,
   and its state is the trace and the number); other types; a
   function given that does input or output, that does not end, or
   that calls [map2]; lists longer than 1001; how the list answered
   is built under [tail_mod_cons]; and the two things that the
   reading takes (above): the test compares runs, and shows neither.

   USED BY: three statements take this claim as a premise:
   [inline_at_calls_statement] and
   [rebuild_ac_dropped_inlined_at_calls_statement]
   (SimplifyApplyContInlineAtCallsSpec.v), and
   [simplify_apply_cont_up_at_calls_statement]
   (SimplifyApplyContUpAtCallsSpec.v).

   This file follows no file of the compiler, with ONE EXCEPTION: the
   eleven lines of [map2] (stdlib/list.ml 136 to 146), which the
   definition of the text transcribes in the monad (the CR above);
   nothing else of that file is transcribed. The lines of
   simplify/simplify_apply_cont_expr.ml are named as
   read, and none of them is taken. *)

From Stdlib Require Import List.
Require Stdlib.Strings.String.
From SimplifyPort Require Import Port_monad.
From SimplifyPort.decl Require ListLabels Stdlib_.
Import ListNotations.

(* ======================================================================== *)
(* 1. The text                                                              *)
(* ======================================================================== *)

(* The text of [map2] (stdlib/list.ml 136 to 146, TRANSCRIBED: the CR
   at the head of this file), in the monad. *)
Fixpoint list_map2_text {A B C : Type} (f : A -> B -> M C) (l1 : list A)
    (l2 : list B) {struct l1} : M (list C) :=
  match l1, l2 with
  | [], [] => ret []
  | [a1], [b1] =>
    let* r1 := f a1 b1 in
    ret [r1]
  | a1 :: a2 :: l1, b1 :: b2 :: l2 =>
    let* r1 := f a1 b1 in
    let* r2 := f a2 b2 in
    let! tmp1 := list_map2_text f l1 l2 in
    ret (r1 :: r2 :: tmp1)
  | _, _ => SimplifyPort.decl.Stdlib_.invalid_arg "List.map2"%string
  end.

(* ======================================================================== *)
(* 2. The claim                                                             *)
(* ======================================================================== *)

(* [ListLabels.map2] runs as its text: with each function, pair of
   lists, fuel and state, the same end, value and state. *)
(* ASSUMED where a statement takes it. A CONTRACT OF TEXT. Read:
   stdlib/list.ml 136 to 146, and stdlib/listLabels.ml. Tested: by a
   test outside this tree, on 2204 inputs, the declared function and
   the extracted text agree (the head of this file says what was run
   and what the test does not show). *)
Definition listlabels_map2_text_claim : Prop :=
  forall (A B C : Type) (f : A -> B -> M C) (l1 : list A) (l2 : list B)
    (n : nat) (st : ocaml_state),
    run (SimplifyPort.decl.ListLabels.map2 f l1 l2) n st
    = run (list_map2_text f l1 l2) n st.
