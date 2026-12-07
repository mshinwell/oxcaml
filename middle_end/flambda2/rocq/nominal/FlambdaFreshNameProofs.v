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

(* The statements of FlambdaFreshNameSpec.v are proved here, each by the
   theorem of the same name of the file that proves it:
   FlambdaFreshQuantifierProofs.v, FlambdaNameAbstractionProofs.v. This
   file needs no review. *)

From OxCamlFlambda2 Require Import FlambdaFreshNameSpec.
From OxCamlFlambda2 Require FlambdaFreshQuantifierProofs
  FlambdaNameAbstractionProofs.

Theorem fresh_name_fresh : fresh_name_fresh_statement.
Proof. exact FlambdaNameAbstractionProofs.fresh_name_fresh. Qed.

Theorem fresh_names_equal_in_turn : fresh_names_equal_in_turn_statement.
Proof. exact FlambdaFreshQuantifierProofs.fresh_names_equal_in_turn. Qed.

Theorem fresh_names_fresh : fresh_names_fresh_statement.
Proof. exact FlambdaFreshQuantifierProofs.fresh_names_fresh. Qed.
