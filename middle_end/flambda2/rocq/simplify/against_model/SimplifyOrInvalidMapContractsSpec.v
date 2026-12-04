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

(* This file declares [or_invalid_map], a group of two contracts about the
   declared function [Or_invalid.map] (decl/Or_invalid.v). Its OCaml source is
   middle_end/flambda2/term_basics/or_invalid.ml, lines 28 to 29: given [Ok]
   of some contents, it returns [Ok] of what the given function returns of
   them; given Invalid, it returns Invalid. The text of [simplify_named] calls
   it on the defining expression returned by reification, and the theorem of
   SimplifyNamedPrimitiveBindsFullySpec.v assumes the group. The two fields
   are unproved claims. README.md explains the terms contract, declared
   function and Rocq text of Simplify.

   The first claim has the form of [tests_defined_at_toplevel] and
   [tests_symbol_projection] (SimplifyReifyKeepsSpec.v): it quantifies over
   every property of what the given function returns. *)

From Simplify Require Import Port_monad.
From Simplify.decl Require Or_invalid.
From SimplifyAgainstModel Require Export
  FlambdaPortIntArithInvalidSpec.

Record or_invalid_map : Prop := {
  (* Of [Ok a] and [f]: if [Or_invalid.map] returns, it returns [Ok b], where
     [b] has every property that holds of all that [f a] returns. Read:
     term_basics/or_invalid.ml 28 to 29. *)
  or_invalid_map_ok :
    forall (A B : Type) (a : A) (f : A -> M B) (Q : B -> Prop),
      if_returns (f a) Q ->
      if_returns
        (Simplify.decl.Or_invalid.map (Simplify.decl.Or_invalid.Ok a)
           f)
        (fun r => exists b : B, r = Simplify.decl.Or_invalid.Ok b /\ Q b);
  (* Of Invalid and any function: if [Or_invalid.map] returns, it returns
     Invalid. Read: term_basics/or_invalid.ml 28 to 29. *)
  or_invalid_map_invalid :
    forall (A B : Type) (f : A -> M B),
      if_returns
        (Simplify.decl.Or_invalid.map
           (Simplify.decl.Or_invalid.Invalid (A := A)) f)
        (fun r => r = Simplify.decl.Or_invalid.Invalid)
}.
