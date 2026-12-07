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


(* Proofs of the statements of FlambdaTypingEnvAlphaSpec.v. Nothing here
   needs review.

   Two terms that are the same up to bound names are equivalent under
   every environment (FlambdaAlphaProofs.alpha_equivalent_sound), so
   under those that satisfy the typing environment; each proof composes
   that equivalence with the relation by a law of refines or of
   equivalent (FlambdaSemanticsLawsProofs.v). *)

From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaSemanticsSpec
  FlambdaSemanticsLawsProofs FlambdaAlphaSpec FlambdaAlphaProofs.
From OxCamlFlambda2Types Require Import FlambdaTypingEnv
  FlambdaTypingEnvRefinementSpec FlambdaTypingEnvAlphaSpec.

Theorem expr_refines_under_from_variant :
  expr_refines_under_from_variant_statement.
Proof.
  intros tenv source variant target Halpha Hrefines vars conts statics hp
    rd Henv.
  apply (refines_trans _ (State variant vars conts statics hp rd)).
  - apply equivalent_refines.
    exact (alpha_equivalent_sound source variant Halpha vars conts statics
             hp rd).
  - exact (Hrefines vars conts statics hp rd Henv).
Qed.

Theorem expr_refines_under_from_target_variant :
  expr_refines_under_from_target_variant_statement.
Proof.
  intros tenv source target variant Halpha Hrefines vars conts statics hp
    rd Henv.
  apply (refines_trans _ (State variant vars conts statics hp rd)).
  - exact (Hrefines vars conts statics hp rd Henv).
  - apply equivalent_refines.
    exact (alpha_equivalent_sound variant target
             (Alpha_sym target variant Halpha) vars conts statics hp rd).
Qed.

Theorem expr_equivalent_under_from_variant :
  expr_equivalent_under_from_variant_statement.
Proof.
  intros tenv e variant e' Halpha Hequiv vars conts statics hp rd Henv.
  apply (equivalent_trans _ (State variant vars conts statics hp rd)).
  - exact (alpha_equivalent_sound e variant Halpha vars conts statics hp
             rd).
  - exact (Hequiv vars conts statics hp rd Henv).
Qed.

Theorem expr_equivalent_under_from_target_variant :
  expr_equivalent_under_from_target_variant_statement.
Proof.
  intros tenv e e' variant Halpha Hequiv vars conts statics hp rd Henv.
  apply (equivalent_trans _ (State variant vars conts statics hp rd)).
  - exact (Hequiv vars conts statics hp rd Henv).
  - apply equivalent_sym.
    exact (alpha_equivalent_sound e' variant Halpha vars conts statics hp
             rd).
Qed.
