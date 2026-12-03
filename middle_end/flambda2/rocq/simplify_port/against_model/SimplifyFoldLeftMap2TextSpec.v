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


(* CR mshinwell: fold_left_map2_aux_text and fold_left_map2_text
   transcribe utils/misc.ml (272-281, the function fold_left_map2 of
   Misc.Stdlib.List; Git blob
   27ccd231f2cb331577a549cb4fc83c825fb9ef87), a file under the
   compiler's licence (LGPL-2.1 with the special exception on linking,
   the file LICENSE at the root of this repository). The remainder is
   written for these proofs: the claim and the comments. The head
   above is the MIT head of this folder. For this mixed file, which
   notice should it carry: the donor's head, this one, or both with
   separately scoped notices? *)

(* A CONTRACT OF TEXT: THE DECLARED [Misc.Stdlib.List.fold_left_map2]
   RUNS AS ITS TEXT.

   WHAT A CONTRACT OF TEXT IS. A claim that a function which the port
   DECLARES (a name with a type and no body, extracted to the
   compiler's own function) runs as a text that is given: with each
   input, fuel and state, the same end, value and state. It is of the
   run alone: it reads no value in the model and names no reading. IT
   IS ASSUMED WHERE A STATEMENT TAKES IT, AND NOT PROVED; it is in the
   tree's standing form for such a claim ([list_fold_right] of the
   group [simples], SimplifySimpleContractsSpec.v;
   [fold_right_text_claim], SimplifySimplesCallsPortSpec.v).

   WHAT IS HERE.
   - [fold_left_map2_aux_text], [fold_left_map2_text]: THE TEXT. The
     function of utils/misc.ml (272 to 281), TRANSCRIBED in the
     notation of Simplify's Rocq text (the CR above): the inner
     function with the results so far in a list, newest in front;
     from the left, the function given on the start and one element
     of each list; at the end of both lists the declared [List.rev]
     on the results, once; where one list ends before the other, the
     declared [Stdlib.invalid_arg] with the string "fold_left_map2".
   - [fold_left_map2_text_claim]: THE CLAIM, a Definition and no field
     of a group: a statement that takes it has it as a premise,
     written in the statement.

   WHY IT IS ASKED. The field [fold_left_map2_inv] of the group
   [library] (SimplifyExprContractsSpec.v) is a rule for an invariant
   in the form of all states: an invariant that names the state of
   each step does not go through it. With this claim a walk in the
   form of the states goes through the fold by induction on the two
   lists. The fold is called where the use of a continuation is
   recorded (env/Continuation_uses_env.v, [add_continuation_use];
   env/continuation_uses_env.ml 80 to 90): one call of
   [T.unknown_with_subkind] and one of [T.meet] for each argument.

   WHAT THE CLAIM DOES NOT SAY. Nothing of what the function given
   does, nothing of what [List.rev] answers and nothing of whether
   [Stdlib.invalid_arg] returns: those are other claims, where a
   statement takes them ([list_rev] of the group [inline_terms],
   SimplifyExprInlineContractsSpec.v, says of [List.rev] that it runs
   as the reverse of the list).

   WHAT MAY NOT HOLD OF THE COMPILER, as far as it is known. The
   claim says of the extracted function what a reading of its ten
   lines says. It stands or not with the extraction of the monad: a
   function given to the compiler's fold is an OCaml function of the
   extracted program, and the claim takes its run inside the fold to
   be its run in the text, in the order of the text.

   TESTED, BY A TEST OUTSIDE THIS TREE, on a file with these two
   definitions of the text. The compiler's function and the OCaml
   that Rocq extracts from the text were run on the same function
   given, start and pair of lists, and compared: the end (returned
   or raised, and what), the value and the state. In one family of
   types, 1188 inputs: 11 functions given (one changes no state and
   does not raise, two change the state, six change the state and
   raise, one of them the fold's own exception, and two raise and
   change no state), 3 starts, and 36 pairs of lists of lengths 0
   to 5 (6 of one length, 15 with the longer one before, 15 with
   the longer one after). In another family of types, 72 inputs.
   The two agree on each of the 1188 and of the 72. NOT SHOWN BY THE
   TEST: the claim at each fuel and state of the model of the run
   (the test is of the extracted OCaml: it has no fuel, and its
   state is what the functions given change, a log and a counter);
   lists longer than 5; other types; a function given that does
   input or output, or that does not end.

   USED BY: [fold_meets_states_statement] and
   [fold_meets_keeps_statement] (SimplifyFoldMeetsStatesSpec.v) take
   this claim as a premise: the fold of the meets, where the use of
   a continuation is recorded, in the form of the states.

   This file follows no file of the compiler, with ONE EXCEPTION: the
   ten lines of [fold_left_map2] (utils/misc.ml 272 to 281), which
   the two definitions of the text transcribe in the monad (the CR
   above). The lines of env/continuation_uses_env.ml are named as
   read, and none of them is taken. *)

From Stdlib Require Import List.
Require Stdlib.Strings.String.
From SimplifyPort Require Import Port_monad.
From SimplifyPort.decl Require List Misc Stdlib_.
Import ListNotations.

(* ======================================================================== *)
(* 1. The text                                                              *)
(* ======================================================================== *)

(* The inner function of [fold_left_map2] (utils/misc.ml 273 to 279,
   TRANSCRIBED: the CR at the head of this file), in the monad: [res]
   has the results so far, the newest in front. *)
Fixpoint fold_left_map2_aux_text {Acc A B R : Type}
    (f : Acc -> A -> B -> M (Acc * R)) (accu : Acc) (res : list R)
    (l1 : list A) (l2 : list B) {struct l1} : M (Acc * list R) :=
  match l1, l2 with
  | [], [] =>
    let! tmp1 := SimplifyPort.decl.List.rev res in
    ret (accu, tmp1)
  | a1 :: l1, a2 :: l2 =>
    let* '(accu', r) := f accu a1 a2 in
    fold_left_map2_aux_text f accu' (r :: res) l1 l2
  | _, _ => SimplifyPort.decl.Stdlib_.invalid_arg "fold_left_map2"%string
  end.

(* The text of [fold_left_map2] (utils/misc.ml 272 and 281,
   TRANSCRIBED): the inner function from no result. *)
Definition fold_left_map2_text {Acc A B R : Type}
    (f : Acc -> A -> B -> M (Acc * R)) (accu : Acc) (l1 : list A)
    (l2 : list B) : M (Acc * list R) :=
  fold_left_map2_aux_text f accu [] l1 l2.

(* ======================================================================== *)
(* 2. The claim                                                             *)
(* ======================================================================== *)

(* [Misc.Stdlib.List.fold_left_map2] runs as its text: with each
   function, start, pair of lists, fuel and state, the same end, value
   and state. *)
(* ASSUMED where a statement takes it. A CONTRACT OF TEXT. Read:
   utils/misc.ml 272 to 281. Tested: by a test outside this tree, on
   1188 and 72 inputs, the declared function and the extracted text
   agree (the head of this file says what was run and what the test
   does not show). *)
Definition fold_left_map2_text_claim : Prop :=
  forall (Acc A B R : Type) (f : Acc -> A -> B -> M (Acc * R)) (accu : Acc)
    (l1 : list A) (l2 : list B) (n : nat) (st : ocaml_state),
    run (SimplifyPort.decl.Misc.Stdlib.List.fold_left_map2 f accu l1 l2) n st
    = run (fold_left_map2_text f accu l1 l2) n st.
