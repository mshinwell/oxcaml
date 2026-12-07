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

(* The statements of FlambdaFiniteSupportExprSpec.v are proved here, each
   by the theorem of the same name of the file that proves it:
   FlambdaAlphaProofs.v, FlambdaNominalInstancesProofs.v,
   FlambdaStateSupportProofs.v. This file needs no review. *)

From OxCamlFlambda2 Require Import FlambdaFiniteSupportExprSpec.
From OxCamlFlambda2 Require FlambdaAlphaProofs FlambdaNominalInstancesProofs
  FlambdaStateSupportProofs.

Theorem binders_distinct_equivariant : binders_distinct_equivariant_statement.
Proof. exact FlambdaAlphaProofs.binders_distinct_equivariant. Qed.

Theorem closed_expr_equal : closed_expr_equal_statement.
Proof. exact FlambdaNominalInstancesProofs.closed_expr_equal. Qed.

Theorem code_closed_equivariant : code_closed_equivariant_statement.
Proof. exact FlambdaAlphaProofs.code_closed_equivariant. Qed.

Theorem expr_finitely_supported : expr_finitely_supported_statement.
Proof. exact FlambdaStateSupportProofs.expr_finitely_supported. Qed.

Theorem free_continuations_equivariant :
  free_continuations_equivariant_statement.
Proof. exact FlambdaAlphaProofs.free_continuations_equivariant. Qed.

Theorem free_variables_equivariant : free_variables_equivariant_statement.
Proof. exact FlambdaAlphaProofs.free_variables_equivariant. Qed.

Theorem named_nominal : named_nominal_statement.
Proof. exact FlambdaNominalInstancesProofs.named_nominal. Qed.

Theorem names_in_scope_equivariant : names_in_scope_equivariant_statement.
Proof. exact FlambdaAlphaProofs.names_in_scope_equivariant. Qed.

Theorem rename_closed_expr_term : rename_closed_expr_term_statement.
Proof. exact FlambdaNominalInstancesProofs.rename_closed_expr_term. Qed.

Theorem rename_expr_compose : rename_expr_compose_statement.
Proof. exact FlambdaAlphaProofs.rename_expr_compose. Qed.

Theorem rename_expr_identity : rename_expr_identity_statement.
Proof. exact FlambdaAlphaProofs.rename_expr_identity. Qed.

Theorem rename_expr_inverse : rename_expr_inverse_statement.
Proof. exact FlambdaAlphaProofs.rename_expr_inverse. Qed.

Theorem simple_nominal : simple_nominal_statement.
Proof. exact FlambdaNominalInstancesProofs.simple_nominal. Qed.

Theorem static_const_nominal : static_const_nominal_statement.
Proof. exact FlambdaNominalInstancesProofs.static_const_nominal. Qed.
