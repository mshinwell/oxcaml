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

(* Sharing known primitive results preserves the behaviours of a term.

   This file is to be reviewed: the statement.

   FlambdaCseSpec.v defines [share_known_primitives] and states that its
   result refines the term. This file states that the two are equivalent.
   A rewrite of the term after Simplify owes the converse refinement, so a
   rewrite that the validation applies to both terms owes the equivalence.

   It holds because of what the pass knows ([all_computed_or_made],
   FlambdaCseSpec.v): each [Let] that the pass rewrites binds the same
   value, and leaves the same heap and read record, as before.

   The README.md of middle_end/flambda2/rocq/ explains the terms
   refinement, equivalent, and the term after. The proofs are in
   FlambdaCseEquivalentProofs.v, which needs no review. *)

From Stdlib Require Import ZArith List.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaSemanticsSpec
  FlambdaCseSpec.
Import ListNotations.

(* The result behaves as the term does, under all environments. *)
Definition share_known_primitives_equivalent_statement : Prop :=
  ∀ e : expr, expr_equivalent e (share_known_primitives e).
