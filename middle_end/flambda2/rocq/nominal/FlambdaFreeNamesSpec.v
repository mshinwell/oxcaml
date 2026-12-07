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

(* The definitions of free names and scope agree when code is closed.
   The free-name functions are [free_variables_of_expr] and
   [free_continuations_of_expr].

   This file is to be reviewed: the six statements.

   The other definitions are the relations [var_free_in_expr] and
   [cont_free_in_expr], the list [free_continuations], and the check of
   scope [expr_in_scope] that the test of inlining uses; the last is
   compared with [names_among]. None of them looks into code: each treats a
   binding of code as mentioning no variable and no continuation. The
   functions do look into code, so the two sides can differ only on a term
   that binds code that is not closed. They agree where [code_closed]
   holds, as it does for every well-formed term. On every term, a name that
   is free by a relation is among the free names that the function gives.

   The README.md of middle_end/flambda2/rocq/ explains the term closed code.
   The proofs are in FlambdaFreeNamesProofs.v. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaContainerTypesSpec
  FlambdaBindersSpec FlambdaNominalSpec FlambdaSemanticsSpec
  FlambdaWellFormedSpec FlambdaNormaliseSpec.
Import ListNotations.

(* When the code is closed, a variable is free by the relation exactly
   when it is in the list of free variables. *)
Definition var_free_agrees_statement : Prop :=
  ∀ (x : variable) (e : expr),
    code_closed e = true ->
    (var_free_in_expr x e <-> among x (free_variables_of_expr e) = true).

Definition cont_free_agrees_statement : Prop :=
  ∀ (k : continuation) (e : expr),
    code_closed e = true ->
    (cont_free_in_expr k e
     <-> among k (free_continuations_of_expr e) = true).

(* Whatever the code, a name that is free by the relation is among the free
   names: the function looks into code and the relation does not. *)
Definition var_free_among_statement : Prop :=
  ∀ (x : variable) (e : expr),
    var_free_in_expr x e -> among x (free_variables_of_expr e) = true.

Definition cont_free_among_statement : Prop :=
  ∀ (k : continuation) (e : expr),
    cont_free_in_expr k e ->
    among k (free_continuations_of_expr e) = true.

(* When the code is closed, both functions give the same list of free
   continuations. *)
Definition free_continuations_agree_statement : Prop :=
  ∀ e : expr,
    code_closed e = true ->
    free_continuations_of_expr e = free_continuations e.

(* When the code is closed, [expr_in_scope] agrees with [names_among]. *)
Definition expr_in_scope_agrees_statement : Prop :=
  ∀ (vs : list variable) (ks : list continuation) (e : expr),
    code_closed e = true ->
    expr_in_scope vs ks e = names_among vs ks e.
