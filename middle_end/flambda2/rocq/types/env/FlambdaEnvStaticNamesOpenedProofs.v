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


(* Proofs of the statements of FlambdaEnvStaticNamesOpenedSpec.v.
   Nothing here needs review.

   A code age relation is relabelled pair by pair, so two renamings
   that move its code ids alike relabel it alike. Each other law is the
   law of a list of openings apart from two lists
   (FlambdaStaticNamesOpenedProofs.opened_all_agrees) with the law that
   two renamings that agree on the two lists of a structure relabel it
   alike. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaContainerTypesSpec
  FlambdaNominalSpec FlambdaStaticNamesSpec FlambdaStaticNamesOpenedSpec
  FlambdaStaticNamesOpenedProofs.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaCodeAgeRelation FlambdaTypingEnv FlambdaTypeRelabelSpec
  FlambdaEnvRelabelSpec FlambdaTypeStaticNamesSpec
  FlambdaTypeStaticNamesProofs FlambdaEnvStaticNamesSpec
  FlambdaEnvStaticNamesProofs FlambdaEnvStaticNamesOpenedSpec.
Import ListNotations.

Theorem relabel_code_age_relation_extensional :
  relabel_code_age_relation_extensional_statement.
Proof.
  intros r r' relation Hids.
  exact (relabel_code_age_relation_alike r r' relation Hids).
Qed.

Theorem relabel_type_opened_all : relabel_type_opened_all_statement.
Proof.
  split.
  - intros r steps t Happart.
    destruct (opened_all_agrees r _ _ steps Happart) as [Hsymbols Hids].
    exact (proj1 relabel_type_extensional _ _ t Hsymbols Hids).
  - intros r steps extension Happart.
    destruct (opened_all_agrees r _ _ steps Happart) as [Hsymbols Hids].
    exact (proj2 relabel_type_extensional _ _ extension Hsymbols Hids).
Qed.

Theorem relabel_typing_env_opened_all : relabel_typing_env_opened_all_statement.
Proof.
  intros r steps tenv Happart.
  destruct (opened_all_agrees r _ _ steps Happart) as [Hsymbols Hids].
  exact (relabel_typing_env_extensional _ _ tenv Hsymbols Hids).
Qed.

Theorem relabel_code_age_relation_opened_all :
  relabel_code_age_relation_opened_all_statement.
Proof.
  intros r steps relation Happart.
  destruct (opened_all_agrees r _ _ steps Happart) as [_ Hids].
  exact (relabel_code_age_relation_extensional _ _ relation Hids).
Qed.
