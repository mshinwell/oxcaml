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

(* Proofs of the statements of FlambdaAlphaObserversSpec.v. There is
   no statement here, and nothing here needs review. Each proof
   composes the relation with the refinement that two terms that are the
   same up to bound names give (FlambdaAlphaProofs.alpha_equivalent_sound).
   For the two statements at the worlds, the unit that is replaced is
   related to its replacement first, where the code of that one unit is
   closed, and the relation given is composed with that by the
   transitivity of the relation of the observers
   (FlambdaObserversLawsProofs.refines_world_observed_trans). *)

From Stdlib Require Import List.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaValueSpec
  FlambdaSemanticsSpec FlambdaSemanticsLawsProofs FlambdaBindersSpec
  FlambdaExitWorldSpec FlambdaRunUnderSpec FlambdaObserversSpec
  FlambdaObserversProofs FlambdaRefinesModuloSpec FlambdaRefinesModuloProofs
  FlambdaObserversLawsSpec FlambdaObserversLawsProofs FlambdaAlphaSpec
  FlambdaAlphaProofs FlambdaAlphaObserversSpec.
Import ListNotations.

(* Where the code of both units is closed. The term that is the same
   as the second unit up to bound names has its code closed too; the
   relation passes to the form under every environment of observers,
   composes there with the refinement that the sameness up to bound
   names gives, and passes back. *)
Lemma observed_variant_both_closed (slots : list value_slot)
    (statics : static_env) (hp : heap) (rd : read_record)
    (e e' e'' : expr) :
  code_closed e = true ->
  code_closed e' = true ->
  static_code_closed statics ->
  alpha_equivalent e' e'' ->
  refines_world (worlds_observed slots) (State e [] [] statics hp rd)
    (State e' [] [] statics hp rd) ->
  refines_world (worlds_observed slots) (State e [] [] statics hp rd)
    (State e'' [] [] statics hp rd).
Proof.
  intros Hclosed Hclosed' Hstatics Halpha Hrefines.
  assert (Hclosed'' : code_closed e'' = true).
  { rewrite <- (alpha_equivalent_code_closed e' e'' Halpha).
    exact Hclosed'. }
  apply (proj1
           (under_observers_worlds slots statics hp rd e e'' Hclosed
              Hclosed'' Hstatics)).
  apply (refines_under_observers_trans slots statics hp rd e e' e'').
  - exact
      (proj2
         (under_observers_worlds slots statics hp rd e e' Hclosed Hclosed'
            Hstatics)
         Hrefines).
  - apply expr_refines_under_observers.
    apply expr_equivalent_refines.
    exact (alpha_equivalent_sound e' e'' Halpha).
Qed.

(* A unit refines itself at the relation of the observers. *)
Lemma observed_refl (slots : list value_slot) (s : state) :
  refines_world (worlds_observed slots) s s.
Proof.
  apply refines_world_refl. apply worlds_observed_reflexive.
Qed.

(* The second unit is related to its replacement, by the lemma at that
   one unit, and the relation given comes before that. *)
Theorem observed_variant : observed_variant_statement.
Proof.
  intros slots statics hp rd e e' e'' Hclosed' Hstatics Halpha Hrefines.
  apply (refines_world_observed_trans slots _ _ _ Hrefines).
  exact (observed_variant_both_closed slots statics hp rd e' e' e'' Hclosed'
           Hclosed' Hstatics Halpha (observed_refl slots _)).
Qed.

(* The same of the first unit: the first unit is related to the term
   that is the same as it up to bound names, and the relation given
   comes after that. *)
Theorem observed_from_variant : observed_from_variant_statement.
Proof.
  intros slots statics hp rd e variant e' Hclosed Hstatics Halpha Hrefines.
  apply (refines_world_observed_trans slots _
           (State variant [] [] statics hp rd) _);
    [ | exact Hrefines ].
  exact (observed_variant_both_closed slots statics hp rd e e variant Hclosed
           Hclosed Hstatics Halpha (observed_refl slots _)).
Qed.

(* Two terms that are the same up to bound names refine each other
   under every environment of observers, in either order. *)
Lemma alpha_refines_under_observers (slots : list value_slot)
    (statics : static_env) (hp : heap) (rd : read_record) (e e' : expr) :
  alpha_equivalent e e' ->
  refines_under_observers slots statics hp rd e e'.
Proof.
  intros Halpha. apply expr_refines_under_observers.
  apply expr_equivalent_refines. exact (alpha_equivalent_sound e e' Halpha).
Qed.

Theorem refines_under_observers_from_variant :
  refines_under_observers_from_variant_statement.
Proof.
  intros slots statics hp rd source variant target Halpha Hrefines.
  exact
    (refines_under_observers_trans slots statics hp rd source variant target
       (alpha_refines_under_observers slots statics hp rd source variant
          Halpha)
       Hrefines).
Qed.

Theorem refines_under_observers_from_target_variant :
  refines_under_observers_from_target_variant_statement.
Proof.
  intros slots statics hp rd source target variant Halpha Hrefines.
  exact
    (refines_under_observers_trans slots statics hp rd source variant target
       Hrefines
       (alpha_refines_under_observers slots statics hp rd variant target
          (Alpha_sym target variant Halpha))).
Qed.

(* Two terms that are the same up to bound names refine each other
   from every continuation environment of a class. *)
Lemma alpha_refines_observed_by (O : cont_value -> Prop)
    (statics : static_env) (hp : heap) (rd : read_record) (e e' : expr) :
  alpha_equivalent e e' -> refines_observed_by O statics hp rd e e'.
Proof.
  intros Halpha conts _.
  apply refines_gives_observed_refines.
  apply equivalent_refines.
  exact (alpha_equivalent_sound e e' Halpha [] conts statics hp rd).
Qed.

Theorem refines_observed_by_from_variant :
  refines_observed_by_from_variant_statement.
Proof.
  intros O statics hp rd source variant target Halpha Hrefines.
  exact
    (refines_observed_by_trans O statics hp rd source variant target
       (alpha_refines_observed_by O statics hp rd source variant Halpha)
       Hrefines).
Qed.

Theorem refines_observed_by_from_target_variant :
  refines_observed_by_from_target_variant_statement.
Proof.
  intros O statics hp rd source target variant Halpha Hrefines.
  exact
    (refines_observed_by_trans O statics hp rd source variant target
       Hrefines
       (alpha_refines_observed_by O statics hp rd variant target
          (Alpha_sym target variant Halpha))).
Qed.
