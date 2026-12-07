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


(* The proofs of the statements of FlambdaModelAlphaVariantSpec.v.
   Nothing here needs review but that each theorem has the statement
   of its name. This file names the model only, and it moves to the
   model with its Spec file. Nothing is assumed.

   Where the proofs come from. The first is an induction on
   [alpha_equivalent], as the model's proof that alpha-equivalent
   terms have the same free names and their code closed together is
   (FlambdaAlphaProofs.alpha_equivalent_same_free_names); each case of
   a binder is the model's FlambdaRangeProofs.numbers_in_range_renamed.
   The second is the model's FlambdaAlphaProofs.alpha_equivalent_sound
   with two lemmas of FlambdaSemanticsLawsProofs.v, [equivalent_refines]
   and [refines_trans], which are applied by name: no line of that
   file, whose head is not the head of this one, is written out here.
   The third is the second at the state in which a unit starts. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlOption OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaContainerTypesSpec
  FlambdaSemanticsSpec FlambdaSemanticsLawsProofs FlambdaContextSpec
  FlambdaNominalSpec FlambdaAlphaSpec FlambdaAlphaProofs
  FlambdaWellFormedSpec FlambdaRangeSpec FlambdaRangeProofs
  FlambdaImportsSpec.
From SimplifyAgainstModel Require Import FlambdaModelAlphaVariantSpec.
Import ListNotations.

(* A term in a context: the numbers of the whole are in range together
   where those of the two terms are. *)
Lemma plug_numbers_in_range (c : context) (e e' : expr) :
  numbers_in_range e = numbers_in_range e' ->
  numbers_in_range (plug c e) = numbers_in_range (plug c e').
Proof.
  intros H.
  induction c; simpl; try rewrite !forallb_app; simpl; try rewrite IHc;
    try reflexivity.
  exact H.
Qed.

Theorem alpha_numbers_in_range : alpha_numbers_in_range_statement.
Proof.
  intros e e' Halpha.
  induction Halpha
    as [ e | e e' _ IH | e e' e'' _ IH1 _ IH2 | c e e' _ IH | r e _ _
       | r x kind d body _ _ | r xs decls slots body _ _ | r k h body _ _
       | r k params metadata handler body _ _
       | r before k params metadata handler after body _ _
       | r before id c after body _ ].
  - reflexivity.
  - symmetry. exact IH.
  - rewrite IH1. exact IH2.
  - apply plug_numbers_in_range, IH.
  - symmetry. apply numbers_in_range_renamed.
  - simpl. rewrite numbers_in_range_renamed. reflexivity.
  - simpl. rewrite numbers_in_range_renamed. reflexivity.
  - simpl. rewrite numbers_in_range_renamed. reflexivity.
  - simpl. rewrite numbers_in_range_renamed. reflexivity.
  - simpl. rewrite !forallb_app. simpl. rewrite numbers_in_range_renamed.
    reflexivity.
  - simpl. rewrite !forallb_app. destruct c. simpl.
    rewrite numbers_in_range_renamed. reflexivity.
Qed.

Theorem refines_from_variant : refines_from_variant_statement.
Proof.
  intros source variant target vars conts statics hp rd Halpha Hrefines.
  apply (refines_trans _ (State variant vars conts statics hp rd));
    [ | exact Hrefines ].
  apply equivalent_refines.
  exact (alpha_equivalent_sound source variant Halpha vars conts statics hp
           rd).
Qed.

Theorem unit_refines_from_variant : unit_refines_from_variant_statement.
Proof.
  intros imports source variant target Halpha Hrefines.
  exact (refines_from_variant source variant target [] []
           (imports_statics imports) empty_heap no_reads Halpha Hrefines).
Qed.
