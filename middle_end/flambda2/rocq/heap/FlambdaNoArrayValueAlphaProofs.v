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


(* Proofs of the statements of FlambdaNoArrayValueAlphaSpec.v. Nothing
   here needs review.

   Two terms that are the same up to bound names make an array together,
   by induction on the derivation of the sameness; so a state with one
   is free of arrays exactly when the state with the other is. Each
   refinement then composes with the equivalence of the two terms
   (FlambdaAlphaProofs.alpha_equivalent_sound). *)

From Stdlib Require Import List Bool.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaSemanticsSpec
  FlambdaSemanticsLawsProofs FlambdaNominalSpec FlambdaContextSpec
  FlambdaAlphaSpec FlambdaAlphaProofs FlambdaNoArrayValueSpec
  FlambdaNoArrayValueProofs FlambdaNoArrayValueObserversSpec
  FlambdaNoArrayValueAlphaSpec.
Import ListNotations.

(* Whether a term with a hole filled makes an array depends on what
   fills the hole only through whether that makes one. *)
Lemma makes_array_plug (c : context) (e e' : expr) :
  makes_array e = makes_array e' ->
  makes_array (plug c e) = makes_array (plug c e').
Proof.
  intros Hsame. induction c; simpl;
    rewrite ?existsb_app; simpl; rewrite ?IHc; try reflexivity.
  exact Hsame.
Qed.

(* Two terms that are the same up to bound names make an array
   together. *)
Lemma alpha_makes_array (e e' : expr) :
  alpha_equivalent e e' -> makes_array e = makes_array e'.
Proof.
  intros Halpha. induction Halpha; simpl;
    rewrite ?existsb_app; simpl;
    rewrite ?rename_makes_array, ?rename_handler_makes_array,
      ?rename_code_makes_array; try reflexivity.
  - symmetry. exact IHHalpha.
  - rewrite IHHalpha1. exact IHHalpha2.
  - apply makes_array_plug. exact IHHalpha.
Qed.

(* A state with a term is free of arrays exactly when the state with a
   term that is the same up to bound names is. *)
Lemma state_free_of_arrays_alpha (e e' : expr) (vars : env)
    (conts : cont_env) (statics : static_env) (hp : heap)
    (rd : read_record) :
  alpha_equivalent e e' ->
  state_free_of_arrays (State e vars conts statics hp rd)
  <-> state_free_of_arrays (State e' vars conts statics hp rd).
Proof.
  intros Halpha. unfold state_free_of_arrays. simpl.
  rewrite (alpha_makes_array e e' Halpha). reflexivity.
Qed.

Theorem expr_refines_free_of_arrays_from_variant :
  expr_refines_free_of_arrays_from_variant_statement.
Proof.
  intros source variant target Halpha Hrefines vars conts statics hp rd
    Hfree.
  apply (refines_trans _ (State variant vars conts statics hp rd)).
  - apply equivalent_refines.
    exact (alpha_equivalent_sound source variant Halpha vars conts statics
             hp rd).
  - apply Hrefines.
    exact (proj1 (state_free_of_arrays_alpha source variant vars conts
                    statics hp rd Halpha) Hfree).
Qed.

Theorem expr_refines_free_of_arrays_from_target_variant :
  expr_refines_free_of_arrays_from_target_variant_statement.
Proof.
  intros source target variant Halpha Hrefines vars conts statics hp rd
    Hfree.
  apply (refines_trans _ (State variant vars conts statics hp rd)).
  - exact (Hrefines vars conts statics hp rd Hfree).
  - apply equivalent_refines.
    exact (alpha_equivalent_sound variant target
             (Alpha_sym target variant Halpha) vars conts statics hp rd).
Qed.
