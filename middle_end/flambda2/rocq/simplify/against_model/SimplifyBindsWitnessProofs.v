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


(* A WITNESS, NOT A RESULT ABOUT SIMPLIFY: the proofs of the
   statements of SimplifyBindsWitnessSpec.v. Nothing here needs review
   but that each theorem has the statement of its name. Nothing is
   assumed in this file, and no statement of it is under a claim
   about the compiler: four theorems are about the model alone, and
   one rearranges the premises on the binding. This file follows no
   file of the compiler.

   The way. The premises on the property hold by what the property
   is. A constant is known under every environment, and its type is
   computed. Of the environment that knows nothing, the model's theorems
   say that it has the invariant, that its types are well formed and
   that it is kinded; it has no name, so no bottom type; the rest is
   computed. Of the environment with one variable, the model's
   theorems on the definition of a variable carry each part over; the
   variable has the unknown type, which is no bottom type. A start
   exists under the first by the model's [starts_always], and under
   the second by its [starts_defined] and [tags_defined]. *)

From Stdlib Require Import ZArith List.
From SimplifyPort Require Import Port_monad Kit_laws.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaValueSpec FlambdaSemanticsSpec FlambdaClosuresSpec
  FlambdaImportsSpec.
From OxCamlFlambda2Types Require Import FlambdaBindingTime
  FlambdaTypeGrammar FlambdaTypeWellFormedSpec FlambdaTypingEnv
  FlambdaTypingEnvSpec
  FlambdaTypingEnvProofs FlambdaTypingEnvInvariantSpec
  FlambdaTypingEnvInvariantProofs FlambdaTypingEnvKindedSpec
  FlambdaTypingEnvKindedProofs FlambdaMeetSpec.
From OxCamlFlambda2Types Require FlambdaProversSpec.
From SimplifyPortAgainstModel Require Import FlambdaModelExitsProofs
  SimplifyBindsWitnessSpec.
Import ListNotations.

(* The name modes of the model. *)
Module Model_mode := FlambdaBindingTime.Name_mode.

(* ======================================================================== *)
(* 1. The two sides                                                         *)
(* ======================================================================== *)

Theorem binds_premises_split : binds_premises_split_statement.
Proof.
  intros R X var_of good good' dacc x tenv x_m d kind_m may_give.
  unfold binds_premises, binds_calls_side, binds_model_side. tauto.
Qed.

(* ======================================================================== *)
(* 2. The property                                                          *)
(* ======================================================================== *)

Theorem property_side_holds : property_side_holds_statement.
Proof.
  split.
  - intros tenv statics valuation H. exact H.
  - intros tenv x_m kind_m d tenv' statics hp hp' rd rd' vars valuation
      valuation' v Hstart _ _ _ _ _ Htags.
    unfold starts, valid_with_tags in Hstart.
    destruct Hstart as (_ & _ & _ & Hvalid & _).
    exact (conj Hvalid Htags).
Qed.

(* ======================================================================== *)
(* 3. A constant as an argument                                             *)
(* ======================================================================== *)

Theorem constant_side : constant_side_statement.
Proof.
  intros tenv c Hwf.
  assert (Hkind : FlambdaTypeGrammar.kind (this_const c) = kind_of_const c).
  { destruct c; try reflexivity.
    match goal with k : flambda_kind |- _ => destruct k end;
      try reflexivity;
      match goal with n : naked_number_kind |- _ => destruct n end;
      reflexivity. }
  assert (Hformed : type_well_formed (this_const c) = true).
  { destruct c; try reflexivity.
    match goal with k : flambda_kind |- _ => destruct k end;
      try reflexivity;
      match goal with n : naked_number_kind |- _ => destruct n end;
      reflexivity. }
  assert (Htype :
    Typing_env.type_simple_in_term_exn tenv (Some Model_mode.normal)
      (Const c)
    = Some (Some (this_const c, Const c))).
  { destruct c; try reflexivity.
    match goal with k : flambda_kind |- _ => destruct k end;
      try reflexivity;
      match goal with n : naked_number_kind |- _ => destruct n end;
      reflexivity. }
  split; [reflexivity | ].
  split; [ | split; [exact (conj Hwf Hformed) | exact Hkind]].
  exists (Const c). split; [ | left; reflexivity].
  split; [reflexivity | ].
  exists (Const c). exact Htype.
Qed.

(* ======================================================================== *)
(* 4. The environment that knows nothing                                    *)
(* ======================================================================== *)

Lemma create_fits : typing_env_fits Typing_env.create.
Proof.
  split; [exact create_invariant | ].
  split; [exact create_types_well_formed | ].
  split; [exact create_kinded | ].
  split; [exact create_equations_kinded | ].
  intros _ n ty mode Hlookup. discriminate Hlookup.
Qed.

Lemma no_statics_valid : statics_valid no_statics.
Proof. cbv. constructor. Qed.

Lemma start_at_create :
  exists valuation : env,
    starts valid_with_tags Typing_env.create no_statics [] valuation.
Proof.
  destruct
    (proj2 (starts_always Typing_env.create no_statics [])
       (create_satisfied _ _))
    as [valuation Hstart].
  unfold starts in Hstart. destruct Hstart as (Hbound & Hsat & Hagrees & _).
  exists valuation. split; [exact Hbound | ]. split; [exact Hsat | ].
  split; [exact Hagrees | ].
  exact (conj no_statics_valid (tags_create valuation)).
Qed.

Theorem model_side_at_start : model_side_at_start_statement.
Proof.
  intros i j c x_m d kind_m. cbv zeta.
  split.
  { split; [reflexivity | ]. split; [reflexivity | ].
    split; [exact create_fits | ].
    exact (conj (proj1 property_side_holds)
             (proj2 property_side_holds Typing_env.create x_m kind_m d)). }
  split;
    [exact
       (constant_side _ (Tagged_immediate i) create_types_well_formed) | ].
  split;
    [exact
       (constant_side _ (Tagged_immediate j) create_types_well_formed) | ].
  split; [exact (constant_side _ c create_types_well_formed) | ].
  split; [exact create_types_well_formed | ].
  split; [intros (k & H1 & _); discriminate H1 | ].
  exact start_at_create.
Qed.

(* ======================================================================== *)
(* 5. The environment with one variable                                     *)
(* ======================================================================== *)

Lemma one_variable_types_well_formed : types_well_formed one_variable_env.
Proof.
  exact
    (add_variable_definition_types_well_formed Typing_env.create
       known_variable Value Model_mode.normal create_types_well_formed).
Qed.

Lemma one_variable_fits : typing_env_fits one_variable_env.
Proof.
  split;
    [exact
       (add_variable_definition_invariant Typing_env.create known_variable
          Value Model_mode.normal create_invariant eq_refl) | ].
  split; [exact one_variable_types_well_formed | ].
  split;
    [exact
       (add_variable_definition_kinded Typing_env.create known_variable
          Value Model_mode.normal eq_refl eq_refl create_kinded) | ].
  split;
    [exact
       (add_variable_definition_equations_kinded Typing_env.create
          known_variable Value Model_mode.normal eq_refl
          create_equations_kinded) | ].
  intros _ n ty mode Hlookup. cbv in Hlookup.
  destruct n as [y | s]; [ | discriminate Hlookup].
  destruct y; try discriminate Hlookup.
  injection Hlookup as <- _. reflexivity.
Qed.

Theorem model_side_with_a_variable : model_side_with_a_variable_statement.
Proof.
  intros j c d kind_m v Hkind. cbv zeta.
  split.
  { split; [reflexivity | ]. split; [reflexivity | ].
    split; [exact one_variable_fits | ].
    exact (conj (proj1 property_side_holds)
             (proj2 property_side_holds one_variable_env result_variable
                kind_m d)). }
  split.
  { split; [reflexivity | ].
    split;
      [ | split;
            [exact (conj one_variable_types_well_formed eq_refl)
            | reflexivity]].
    exists (Var known_variable). split; [ | left; reflexivity].
    split; [reflexivity | ].
    exists (Var known_variable). reflexivity. }
  split;
    [exact
       (constant_side _ (Tagged_immediate j)
          one_variable_types_well_formed) | ].
  split; [exact (constant_side _ c one_variable_types_well_formed) | ].
  split; [exact one_variable_types_well_formed | ].
  split; [intros (k & H1 & _); discriminate H1 | ].
  destruct start_at_create as [valuation Hstart].
  exists ((known_variable, v) :: valuation).
  apply
    (starts_defined valid_with_tags valid_with_tags Typing_env.create
       no_statics [] valuation known_variable Value v eq_refl eq_refl Hkind
       Hstart).
  split; [exact no_statics_valid | ].
  exact
    (tags_defined valuation Typing_env.create known_variable Value
       Model_mode.normal v eq_refl eq_refl (tags_create valuation)).
Qed.
