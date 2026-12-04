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

(* THE CONTRACTS OF THE JOIN AT A JOIN POINT: the claims about the
   compiler that the theorems about [join] and about the cases of
   [compute_handler_env] of Join_points.v in which a join is made
   take, beside the groups that the theorems before them take. ONE
   NEW GROUP: [join_calls], and one definition, [runs_as]. It changes
   no other group.

   A CONTRACT IS ASSUMED, NOT PROVED. Each field has one line of what
   it says and one line of evidence that begins ASSUMED. The lines of
   the OCaml original are under the tree of this commit (stdlib/ is
   at its root; simplify/ is under middle_end/flambda2/).

   NO FIELD IS A GENERAL CLAIM THAT A FUNCTION RETURNS. Each says what
   holds of what a function returns, wherever it returns.
   ONE FIELD IS OF ANOTHER KIND THAN THE OTHERS: [cse_join_getters]
   says that a function of the compiler tells the functions that it
   is given apart only by what they do on the uses that it is given.
   It is what lets a statement speak of a call of that function
   WITHOUT WRITING THE FUNCTIONS THAT THE COMPILER GIVES IT.
   LIMITS: those of SimplifyContractsSpec.v.

   This file follows no file of the compiler: the lines that it names
   as read are named, and none is taken.

   WHICH JOIN AND WHICH MEET are meant in this file: README.md of this
   folder, at those words. *)

From Stdlib Require Import ZArith List.
From SimplifyPort Require Import Port_monad Kit_laws.
From SimplifyPort.decl Require Apply_cont_rewrite_id Bound_parameters
  Common_subexpression_elimination Flambda2_types List.
From SimplifyPortAgainstModel Require Export FlambdaPortIntArithInvalidSpec.
Import ListNotations.

(* ======================================================================== *)
(* 1. Two functions that the join calls                                     *)
(* ======================================================================== *)

(* Two computations run the same: with every fuel and from every
   state they end the same, with the same state. *)
Definition runs_as {A : Type} (m m' : M A) : Prop :=
  forall (n : nat) (s : ocaml_state), run m n s = run m' n s.

Record join_calls : Prop := {
  (* [List.filter_map], where every call answers an element: what
     holds of the element that each call answers, for the element at
     one place, holds of the element returned at that place. So no
     element is dropped. NOTHING IS CLAIMED where a call answers no
     element. *)
  (* ASSUMED. Read: stdlib/list.ml 283 to 288. Tested: by a test
     outside this tree, on 27 November 2026: the compiler's
     [List.filter_map] with a function that answers an element on
     every element, on 6 lists built by hand: the list returned has
     the length of the list given and is, place by place, what the
     function answers, in 6 of 6; a control (a function that answers
     no element on some elements, where the field claims nothing)
     returns a list of another length in 4 of 4. *)
  filter_map_inv :
    forall (A B : Type) (f : A -> M (option B)) (l : list A)
      (holds : A -> B -> Prop),
      (forall a : A,
         In a l ->
         if_returns (f a) (fun r => exists b : B, r = Some b /\ holds a b)) ->
      if_returns (SimplifyPort.decl.List.filter_map f l)
        (fun l' => Forall2 holds l l');
  (* The join of the equations of common subexpressions
     ([Common_subexpression_elimination.join]) uses its three getters
     only by calling them on the uses that it is given: with three
     other getters that run the same on each of those uses
     ([runs_as]), what holds of what it returns, wherever it returns,
     holds too. *)
  (* ASSUMED. Read: simplify/common_subexpression_elimination.ml 464
     to 481 (the three getters are called on the elements of the list
     of the uses, in one [List.map], and nowhere else).
     IT IS A PARTICULAR CLAIM ABOUT THIS FUNCTION OF THE COMPILER, an
     extensionality in its getters on the uses given: assumed, not
     proved here. MAY FAIL IF the function told two getters apart
     otherwise than by what they do on the uses given.
     WHAT THE FIELD SAYS AND DOES NOT SAY: its premise about the
     getters is [runs_as] (each pair ends the same, with the same
     state, with every fuel and from every state); its conclusion
     carries a property that holds of EVERY return of the join with
     the first getters to every return with the second. IT DOES NOT
     PAIR TWO RUNS OF THE JOIN from one state.
     Tested: by a test outside this tree, on 27 November 2026: the
     compiler's function on 6 lists of uses (of 0 to 3 uses) and 2
     lists of parameters, built by hand, with THREE TRIPLES OF GETTERS
     that agree on the uses given (the fields of a use; the same on
     the uses given and those of another use elsewhere; the same with
     ONE COUNTER THAT THE THREE GETTERS SHARE): the three answers are
     the same AS PRINTED in 12 of 12 (an answer in 8, none in 4), and
     the counter is at three times the number of the uses in 12 of 12
     (THE TOTAL of the calls of the three getters: the test does not
     count the calls of one getter, nor those on one use); a control
     (a triple that differs on a use given) differs in 8 of 8.
     WHAT IS COMPARED IS A PRINTED PROJECTION OF THE ANSWERS, no
     equality of values: four parts are printed; each new variable
     that the function makes is named by its place among the extra
     parameters; the lines of the extension are sorted; of the
     allowed names only the names are taken, sorted.
     THE TEST IS NOT OF THE PREMISE AS IT IS STATED: the getters of
     the test return the same values, and the counting ones change
     the counter, so they do not end with the same state; the calls
     of the test start from different states (the function makes new
     variables at each call). A TEST OF SOME TRIPLES DOES NOT SHOW
     THE CLAIM OF EVERY TRIPLE. *)
  cse_join_getters :
    forall (A : Type) (te : SimplifyPort.decl.Flambda2_types.Typing_env.t)
      (cse : SimplifyPort.decl.Common_subexpression_elimination.t)
      (uses : list A)
      (get_te get_te' : A -> M SimplifyPort.decl.Flambda2_types.Typing_env.t)
      (get_id get_id' : A -> M SimplifyPort.decl.Apply_cont_rewrite_id.t)
      (get_cse get_cse' :
         A -> M SimplifyPort.decl.Common_subexpression_elimination.t)
      (params : SimplifyPort.decl.Bound_parameters.t)
      (Q :
         option
           SimplifyPort.decl.Common_subexpression_elimination.Join_result.t ->
         Prop),
      (forall u : A, In u uses -> runs_as (get_te u) (get_te' u)) ->
      (forall u : A, In u uses -> runs_as (get_id u) (get_id' u)) ->
      (forall u : A, In u uses -> runs_as (get_cse u) (get_cse' u)) ->
      if_returns
        (SimplifyPort.decl.Common_subexpression_elimination.join te cse uses
           get_te get_id get_cse params)
        Q ->
      if_returns
        (SimplifyPort.decl.Common_subexpression_elimination.join te cse uses
           get_te' get_id' get_cse' params)
        Q
}.
