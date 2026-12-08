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


(* The proofs of the statements of FlambdaModelResultTypesFitSpec.v.
   Nothing here needs review but that each theorem has the statement
   of its name. This file names the model only, and it moves to the
   model with its Spec file. Nothing is assumed. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaContainerTypesSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeWellFormedSpec FlambdaTypeWellFormedProofs FlambdaTypingEnv
  FlambdaTypingEnvKindedSpec FlambdaMeetSpec FlambdaMeetEnvProofs.
From SimplifyAgainstModel Require Import FlambdaModelResultTypesFitSpec.
Import ListNotations.

Local Open Scope Z_scope.

Theorem this_const_fits : this_const_fits_statement.
Proof.
  intros tenv c. unfold this_const.
  apply type_fits_alias; [ reflexivity | ].
  exact (kind_type_for_const c).
Qed.

(* A well-formed type that has no variable, no alias and no equation
   fits every environment. *)
Lemma no_name_fits (tenv : Typing_env.t) (ty : flambda_type) :
  type_well_formed ty = true ->
  free_variables ty = [] ->
  aliases_with_kinds ty = [] ->
  equation_names_with_kinds ty = [] ->
  type_fits tenv ty.
Proof.
  intros Hwf Hfree Haliases Hequations. split; [ exact Hwf | ]. split.
  { intros x Hin. rewrite Hfree in Hin. destruct Hin. }
  split.
  - intros s kind Hin. rewrite Haliases in Hin. destruct Hin.
  - intros n kind Hin. rewrite Hequations in Hin. destruct Hin.
Qed.

Theorem result_types_fit : result_types_fit_statement.
Proof.
  intros tenv imms. split; [ | split ].
  - destruct imms as [ | i [ | i' imms]].
    + apply no_name_fits; reflexivity.
    + exact (this_const_fits tenv (Tagged_immediate i)).
    + apply no_name_fits;
        [ exact (these_tagged_immediates_well_formed (i :: i' :: imms))
        | reflexivity | reflexivity | reflexivity ].
  - destruct imms as [ | i [ | i' imms]].
    + apply no_name_fits; reflexivity.
    + exact (this_const_fits tenv (Naked_immediate i)).
    + apply no_name_fits;
        [ exact (these_naked_immediates_well_formed (i :: i' :: imms))
        | reflexivity | reflexivity | reflexivity ].
  - apply no_name_fits; reflexivity.
Qed.
