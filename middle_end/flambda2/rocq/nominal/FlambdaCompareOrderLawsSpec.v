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

(* [expr_says_at_least] with no names paired is transitive; renaming keeps it.

   This file is to be reviewed: the statements.

   [expr_says_at_least] compares two terms up to their bound names, and
   lets the first state more about its parameters than the second. This
   file states two of its laws, which the proof of
   [expr_says_at_least_renamed_alike_statement] uses:
   - with no names paired, it is transitive
     ([expr_says_at_least_transitive_statement]);
   - renaming both terms, and the names paired so far, does not change
     its answer ([expr_says_at_least_equivariant_statement]).

   The README.md of middle_end/flambda2/rocq/ explains what is to be
   reviewed and what is trusted. Nothing is trusted here. The proofs are
   in FlambdaCompareOrderLawsProofs.v, which needs no review. *)

From Stdlib Require Import ZArith List.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaSemanticsSpec
  FlambdaNominalSpec FlambdaCompareSpec FlambdaCompareAlphaSpec
  FlambdaCompareOrderSpec.
Import ListNotations.

Definition expr_says_at_least_transitive_statement : Prop :=
  ∀ e e' e'' : expr,
    expr_says_at_least [] [] e e' = true ->
    expr_says_at_least [] [] e' e'' = true ->
    expr_says_at_least [] [] e e'' = true.

(* This is [expr_eqb_equivariant_statement] for this comparison.
   Nothing is asked of the terms. *)
Definition expr_says_at_least_equivariant_statement : Prop :=
  ∀ (r : renaming) (vm km : name_map) (e e' : expr),
    expr_says_at_least (rename_name_map (rename_variable r) vm)
      (rename_name_map (rename_continuation r) km) (rename_expr r e)
      (rename_expr r e')
    = expr_says_at_least vm km e e'.
