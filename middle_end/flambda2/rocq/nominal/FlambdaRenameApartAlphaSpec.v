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

(* This file says when [renamed_apart_avoiding] gives an alpha-equivalent term.

   This file is to be reviewed: the two statements.

   The candidate [renamed_apart_avoiding] gives each variable and
   continuation binder of a term a name that no variable or continuation of
   the term has. The normalisation [rename_apart_avoiding] uses another
   candidate, [canonical_avoiding], and keeps it only where the comparison
   [expr_eqb] accepts it as the term up to bound names. This file states:

   - [renamed_apart_avoiding_alpha_statement]: the candidate is
     alpha-equivalent to the term if the term's code is closed and the term
     passes [binders_distinct], which requires the names at each binder to
     be distinct and each recursive continuation group to be nonempty.
   - [renamed_apart_repeated_parameter_statement]: the check is needed.
     In one example, a handler repeats a parameter and the candidate has
     two names where the term has one; it is not alpha-equivalent to the
     term, yet the comparison accepts it.

   Closed code ([code_closed]) is needed because the rules of
   [alpha_equivalent] that rename a binder ask it of the scope. The
   README.md of middle_end/flambda2/rocq/ explains the terms
   alpha-equivalent and closed code.

   Nothing is trusted here. The proofs are in
   FlambdaRenameApartAlphaProofs.v. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaBindersSpec
  FlambdaCompareSpec FlambdaNominalSpec FlambdaAlphaSpec
  FlambdaRenameApartSpec.
Import ListNotations.

(* The candidate of a term whose code is closed and which passes
   [binders_distinct] is alpha-equivalent to the term, whatever
   continuations its new names avoid. *)
Definition renamed_apart_avoiding_alpha_statement : Prop :=
  ∀ (avoid : list continuation) (e : expr),
    code_closed e = true ->
    binders_distinct e = true ->
    alpha_equivalent e (renamed_apart_avoiding avoid e).

(* There is a term with closed code in which a handler repeats a
   parameter. The comparison accepts its candidate with no continuations
   to avoid, although the two terms are not alpha-equivalent. *)
Definition renamed_apart_repeated_parameter_statement : Prop :=
  ∃ e : expr,
    code_closed e = true
    ∧ binders_distinct e = false
    ∧ ~ alpha_equivalent e (renamed_apart_avoiding [] e)
    ∧ expr_eqb [] [] e (renamed_apart_avoiding [] e) = true.
