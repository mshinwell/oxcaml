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

(* With closed code and distinct binders, comparison decides alpha-equivalence.

   This file is to be reviewed: the statements.

   FlambdaCompareAlphaSpec.v says that [expr_eqb] with no names paired
   accepts every two alpha-equivalent terms. Here is the converse, for terms
   whose code is closed and whose binders repeat no name ([binders_distinct]):
   on such terms the two relations are the same
   ([expr_eqb_iff_alpha_equivalent_statement]). Neither condition can be left
   out. The repeated-parameter example uses two terms that bind no code, one
   with a handler that repeats a parameter. The open-code example uses two
   terms with distinct binders whose code is not closed. In each the
   comparison accepts terms that are not alpha-equivalent. The README.md of
   middle_end/flambda2/rocq/ explains closed code.

   The proofs follow the compiler's comparison of two binders
   (Name_abstraction.pattern_match_pair), which exchanges the bound names of
   both sides for the same fresh names. Nothing is trusted here. The proofs
   are in FlambdaCompareConverseProofs.v, which needs no review. *)

From Stdlib Require Import ZArith List.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaBindersSpec
  FlambdaNominalSpec FlambdaAlphaSpec FlambdaCompareSpec
  FlambdaFreshQuantifierSpec FlambdaFreshBindersSpec.
Import ListNotations.

Definition expr_eqb_alpha_equivalent_statement : Prop :=
  ∀ e e' : expr,
    code_closed e = true ->
    code_closed e' = true ->
    binders_distinct e = true ->
    binders_distinct e' = true ->
    expr_eqb [] [] e e' = true ->
    alpha_equivalent e e'.

Definition expr_eqb_iff_alpha_equivalent_statement : Prop :=
  ∀ e e' : expr,
    code_closed e = true ->
    code_closed e' = true ->
    binders_distinct e = true ->
    binders_distinct e' = true ->
    (expr_eqb [] [] e e' = true <-> alpha_equivalent e e').

(* A [Let] is a name abstraction of its variable over its body. The
   quantifier И ([for_fresh]) says that its proposition holds for every name
   outside some finite set. *)
Definition alpha_let_iff_statement : Prop :=
  ∀ (x x' : variable) (kind kind' : flambda_kind)
    (defining_expr defining_expr' : named) (body body' : expr),
    code_closed body = true ->
    code_closed body' = true ->
    binders_distinct body = true ->
    binders_distinct body' = true ->
    (alpha_equivalent (Let x kind defining_expr body)
       (Let x' kind' defining_expr' body')
     <-> kind = kind'
         ∧ defining_expr = defining_expr'
         ∧ И fresh,
             alpha_equivalent (rename_expr (swap_variable x fresh) body)
               (rename_expr (swap_variable x' fresh) body')).
