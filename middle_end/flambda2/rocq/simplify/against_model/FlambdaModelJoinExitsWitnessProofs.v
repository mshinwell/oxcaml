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


(* Proofs of the statements of FlambdaModelJoinExitsWitnessSpec.v.
   Nothing here needs review but that each theorem has the statement
   of its name. Nothing is assumed. The valuations are those of the
   theorem [tags_do_not_pass_join] of
   FlambdaModelTagsJoinInstanceProofs.v, at the empty static
   environment. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList OxCamlOption.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaContainerTypesSpec
  FlambdaValueSpec FlambdaSemanticsSpec FlambdaClosuresSpec FlambdaRangeSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaBindingTime FlambdaTypingEnv
  FlambdaTypingEnvSpec FlambdaJoinEnv FlambdaJoinSpec.
From SimplifyAgainstModel Require Import FlambdaModelTagsSpec
  FlambdaModelExitsSpec FlambdaModelJoinExitsSpec
  FlambdaModelTagsJoinInstanceSpec FlambdaModelTagsJoinInstanceProofs
  FlambdaModelJoinExitsWitnessSpec.
Import ListNotations.

Theorem target_good_run_parts : target_good_run_parts_statement.
Proof.
  intros A good good_use good_h params applications inputs target analysis.
  unfold target_good, target_good_run. split.
  - intros H index application use statics valuation valuation' valuation_use
      valuation'' vs
      (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12).
    exact
      (H index application use statics valuation valuation' valuation_use
         valuation'' vs H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12).
  - intros H index application use statics valuation valuation' valuation_use
      valuation'' vs H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12.
    apply
      (H index application use statics valuation valuation' valuation_use
         valuation'' vs).
    exact
      (conj H1
         (conj H2
            (conj H3
               (conj H4
                  (conj H5
                     (conj H6
                        (conj H7
                           (conj H8 (conj H9 (conj H10 (conj H11 H12))))))))))).
Qed.

(* The empty static environment is valid and in range. *)
Lemma empty_statics_valid : statics_valid empty_static_env.
Proof. apply Forall_nil. Qed.

Lemma empty_statics_in_range : statics_in_range empty_static_env.
Proof. split; intros a b H; destruct H. Qed.

Theorem target_good_run_witnessed : target_good_run_witnessed_statement.
Proof.
  destruct (tags_do_not_pass_join empty_static_env)
    as (use & target & analysis & Huse & Hjoined & Hsat_use & Hsat_source
        & Htags_use & Hvalued_use & Hsat_target & Hagrees_use
        & Hagrees_source & Hdefined & Hcanonical & Hvalued_target & Hno).
  assert
    (Hgood_use :
       valid_tags_in_range use empty_static_env
         tags_instance_valuation_of_use).
  { split; [exact empty_statics_valid | split; [exact Htags_use | ]].
    split; [exact empty_statics_in_range | exact Hvalued_use]. }
  exists use, target, analysis.
  split; [exact Hjoined | split; [ | split; [exact Hsat_source | split]]].
  - unfold target_good_run. cbn [fst nth_error bind_params].
    split; [reflexivity | split; [exact Huse | split; [exact Hgood_use | ]]].
    split; [reflexivity | split; [intros x _; reflexivity | ]].
    split; [exact Hsat_use | split; [exact Hgood_use | ]].
    split; [exact Hsat_target | split; [exact Hagrees_use | ]].
    split; [exact Hagrees_source | split; [exact Hdefined | ]].
    exact Hcanonical.
  - split; [exact empty_statics_valid | ].
    split; [exact empty_statics_in_range | exact Hvalued_target].
  - exact (Hno tags_instance_valuation_of_target Hagrees_use).
Qed.
