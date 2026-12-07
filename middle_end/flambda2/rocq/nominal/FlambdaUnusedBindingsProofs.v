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

(* The statements of FlambdaUnusedBindingsSpec.v are proved here, each by
   the theorem of the same name of the file that proves it:
   FlambdaCanonicalFreeNamesProofs.v, FlambdaNominalProofs.v. This file
   needs no review. *)

From OxCamlFlambda2 Require Import FlambdaUnusedBindingsSpec.
From OxCamlFlambda2 Require FlambdaCanonicalFreeNamesProofs
  FlambdaNominalProofs.

Theorem unused_let : unused_let_statement.
Proof. exact FlambdaNominalProofs.unused_let. Qed.

Theorem unused_let_canonical : unused_let_canonical_statement.
Proof. exact FlambdaCanonicalFreeNamesProofs.unused_let_canonical. Qed.

Theorem unused_let_cont : unused_let_cont_statement.
Proof. exact FlambdaNominalProofs.unused_let_cont. Qed.

Theorem unused_let_cont_canonical : unused_let_cont_canonical_statement.
Proof. exact FlambdaCanonicalFreeNamesProofs.unused_let_cont_canonical. Qed.

Theorem unused_let_cont_recursive : unused_let_cont_recursive_statement.
Proof. exact FlambdaNominalProofs.unused_let_cont_recursive. Qed.

Theorem unused_let_cont_recursive_canonical :
  unused_let_cont_recursive_canonical_statement.
Proof. exact
  FlambdaCanonicalFreeNamesProofs.unused_let_cont_recursive_canonical. Qed.
