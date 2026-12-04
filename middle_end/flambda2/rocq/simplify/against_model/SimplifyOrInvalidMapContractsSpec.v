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

(* THE CONTRACT OF [Or_invalid.map]: two claims about one declared
   function of the compiler that is given a function, in ONE GROUP,
   [or_invalid_map]. The theorem of
   SimplifyNamedPrimitiveBindsFullySpec.v takes it: the text of
   [simplify_named] calls [Or_invalid.map] on what reification
   returns.

   A CONTRACT IS ASSUMED, NOT PROVED, as in SimplifyContractsSpec.v:
   each field has one line of what it says and one line of evidence
   that begins ASSUMED. Evidence is no proof. A file without a folder
   before it is under middle_end/flambda2/ of the tree of this
   commit. THE LIMITS of every theorem over the contracts are in the
   head of SimplifyContractsSpec.v. NO FIELD SAYS THAT THE FUNCTION
   RETURNS.

   WHAT THE FUNCTION IS. [Or_invalid.map] is declared
   (decl/Or_invalid.v): the Rocq text of Simplify has no text of it.
   READ, of the compiler: term_basics/or_invalid.ml 28 to 29. Of [Ok]
   of contents it returns [Ok] of what the function given returns of
   the contents; of Invalid it returns Invalid.

   THE FORM OF THE FIRST CLAIM: "FOR EVERY PROPERTY". A claim of text
   cannot be made of a declared function that has no text. In its
   place: FOR EVERY PROPERTY [Q] that everything that the function
   given returns of the contents has (at every fuel and from every
   state), what [Or_invalid.map] returns of [Ok] of the contents is
   [Ok] of something that has [Q]. So what is under the [Ok] is
   something that the function given could return of the contents;
   no line of [Or_invalid.map] is written. It is the form of the two
   predicates of SimplifyReifyKeepsSpec.v
   ([tests_defined_at_toplevel], [tests_symbol_projection]).
   WHAT THE TWO CLAIMS DO NOT SAY: that [Or_invalid.map] returns; how
   many times it calls the function given, or from which state; what
   state it leaves.

   WHAT WAS TESTED, on 27 November 2026, outside this tree, ON
   INPUTS BUILT BY HAND (no run of Simplify on a term): the
   compiler's [Or_invalid.map], on values and functions of several
   types, and the call that [simplify_named] makes of it, on
   accumulators and terms made with the compiler's own functions.
   The line of evidence of each field says what was tried. LIMITS:
   the types and the functions tried; one state at each call; the
   state after a call is not compared; the built tree of the test
   is of another commit than this one. A test is no proof.

   This file follows no file of the compiler: the lines that it
   names as read are named, and none is taken. *)

From SimplifyPort Require Import Port_monad.
From SimplifyPort.decl Require Or_invalid.
From SimplifyPortAgainstModel Require Export
  FlambdaPortIntArithInvalidSpec.

Record or_invalid_map : Prop := {
  (* Of [Ok a] and a function: IF IT RETURNS, it returns [Ok b] for a
     [b] that has every property that everything that the function
     returns of [a] has. *)
  (* ASSUMED. Read: term_basics/or_invalid.ml 28 to 29 (of [Ok] of
     contents: [Ok] of what the function returns of the contents).
     FALSE IF, for some contents and some function, it returns and
     what is returned is not [Ok] of a value that the function
     returns of those contents, from some state and at some fuel.
     Tested, outside this tree, on inputs built by hand: on 79
     inputs (a value and a function, of several types), it returns
     on 67, and on each of the 67 what is returned is [Ok] of
     PHYSICALLY THE VALUE that a call of the function on the
     contents returned; none is against the claim. On the 12 others
     the function raises an exception, and [Or_invalid.map] raises
     that exception: the claim says nothing there. THE TEST ASKS
     MORE THAN THE CLAIM SAYS: that what is under [Ok] is a value
     that a call of the function on the contents, which the test
     records, returned. Three wrong functions in its place were
     tried as controls. The one that answers Invalid of [Ok] fails
     on 79 of 79, and is against this claim on each. The one that
     answers [Ok] of the contents and does not call the function
     fails on 79 of 79 BY WHAT THE TEST ASKS (no call is recorded):
     THAT IS NOT 79 INPUTS AGAINST THIS CLAIM, since where a function
     returns its argument [Ok] of the contents has every property
     that the claim asks. (The third answers [Ok] of Invalid, which
     is not against this claim.) And
     the call that [simplify_named] makes, on 12 inputs (2
     accumulators, 6 terms): what is returned is, word for word,
     what the direct call of the function on the contents returns,
     on 12 of 12; against the direct call on another term it
     differs on 12 of 12. *)
  or_invalid_map_ok :
    forall (A B : Type) (a : A) (f : A -> M B) (Q : B -> Prop),
      if_returns (f a) Q ->
      if_returns
        (SimplifyPort.decl.Or_invalid.map (SimplifyPort.decl.Or_invalid.Ok a)
           f)
        (fun r => exists b : B, r = SimplifyPort.decl.Or_invalid.Ok b /\ Q b);
  (* Of Invalid and a function: IF IT RETURNS, it returns Invalid. *)
  (* ASSUMED. Read: term_basics/or_invalid.ml 28 to 29 (of Invalid:
     Invalid).
     Tested, outside this tree, by the same test: on 29 functions,
     what is returned of Invalid is Invalid on 29 of 29, and the
     function is not called (functions that raise when they are
     called are among them). The control that answers [Ok] of
     Invalid fails on 29 of 29; the two other controls are not
     against this claim. *)
  or_invalid_map_invalid :
    forall (A B : Type) (f : A -> M B),
      if_returns
        (SimplifyPort.decl.Or_invalid.map
           (SimplifyPort.decl.Or_invalid.Invalid (A := A)) f)
        (fun r => r = SimplifyPort.decl.Or_invalid.Invalid)
}.
