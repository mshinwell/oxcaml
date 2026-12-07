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

(* The choice of names that a list does not hold.

   This file is to be reviewed: [fresh_name] and [fresh_names], which
   make names that a list does not hold. In this order:
   - [fresh_name]: the name after the greatest of a list. It is not in
     the list ([fresh_name_fresh_statement]);
   - [distinct_outside]: the names of a list differ from one another and
     none is in a second list;
   - [names_from] and [fresh_names]: as many names as asked for, the
     first being [fresh_name] of the names to avoid and the others
     following it. They are distinct and outside the names to avoid
     ([fresh_names_fresh_statement]);
   - [fresh_names_in_turn]: the same names made one at a time, each
     avoided by the next. No function calls it; it says what
     [fresh_names] computes ([fresh_names_equal_in_turn_statement]).

   A statement of the model does not depend on which name these
   functions give: FlambdaFreshQuantifierSpec.v has the quantifier "for
   every name that is fresh enough" and its laws. The proofs are in
   FlambdaFreshNameProofs.v, which needs no review. The README.md of
   middle_end/flambda2/rocq/ explains the term to be reviewed. *)

From Stdlib Require Import ZArith List.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaContainerTypesSpec.
Import ListNotations.

(* A name that is not in a set: one greater than all of them. *)
Definition fresh_name (names : list positive) : positive :=
  Pos.succ (fold_right Pos.max xH names).

Definition fresh_name_fresh_statement : Prop :=
  ∀ names : list positive, among (fresh_name names) names = false.

(* The names of a list are different from one another and outside a
   set. *)
Definition distinct_outside (avoid names : list positive) : Prop :=
  distinct names = true
  ∧ ∀ name : positive, among name names = true -> among name avoid = false.

(* A name and those that follow it, as many as asked for. *)
Fixpoint names_from (count : nat) (first : positive) : list positive :=
  match count with
  | O => []
  | S count => first :: names_from count (Pos.succ first)
  end.

(* As many names as asked for, different from one another and outside a
   list: the name that [fresh_name] makes
   for the list, and those that follow it. A function that makes several
   names takes the names to avoid and calls this. The greatest of the
   names to avoid is looked for once, whatever the number of names
   asked for. *)
Definition fresh_names (count : nat) (avoid : list positive)
    : list positive :=
  names_from count (fresh_name avoid).

Definition fresh_names_fresh_statement : Prop :=
  ∀ (count : nat) (avoid : list positive),
    length (fresh_names count avoid) = count
    ∧ distinct_outside avoid (fresh_names count avoid).

(* The same names made one at a time: [fresh_name] again and again, each
   name made being one that the next avoids. It goes through the whole
   list to avoid, which grows by each name made, once for each name
   that it makes; it is here to say what [fresh_names] computes, and no
   function calls it. *)
Fixpoint fresh_names_in_turn (count : nat) (avoid : list positive)
    : list positive :=
  match count with
  | O => []
  | S count =>
    let name := fresh_name avoid in
    name :: fresh_names_in_turn count (name :: avoid)
  end.

Definition fresh_names_equal_in_turn_statement : Prop :=
  ∀ (count : nat) (avoid : list positive),
    fresh_names count avoid = fresh_names_in_turn count avoid.
