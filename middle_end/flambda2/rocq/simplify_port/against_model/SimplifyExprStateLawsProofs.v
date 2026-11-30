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


(* The proofs of SimplifyExprStateLawsSpec.v.

   This file follows no file of the compiler. *)

From SimplifyPort Require Import Port_monad Kit_laws.
From SimplifyPortAgainstModel Require Import SimplifyExprReadingsSpec
  SimplifyExprUpReadingsSpec SimplifyExprRewriteReadingsSpec
  SimplifyMachineSpec SimplifyCodesSpec SimplifyCodesDecl
  SimplifyStatesSpec SimplifyStateLawsMachineSpec SimplifyExprStateLawsSpec.

Theorem port_reading_follows : port_reading_follows_statement.
Proof. intros St ca cb R. split; split; intro H; exact H. Qed.

Theorem expr_state_laws_of_no_state : expr_state_laws_of_no_state_statement.
Proof.
  intros St X U W.
  constructor; intros; unfold reading_follows; intros; reflexivity.
Qed.

Theorem text_held_laws_iff : text_held_laws_iff_statement.
Proof.
  intros St Xs Ws. unfold port_text_held_laws. split.
  - intros [F1 F2 F3 F4 F5 F6 F7 F8 F9]. constructor; assumption.
  - intros [F1 F2 F3 F4 F5 F6 F7 F8 F9]. constructor; assumption.
Qed.
