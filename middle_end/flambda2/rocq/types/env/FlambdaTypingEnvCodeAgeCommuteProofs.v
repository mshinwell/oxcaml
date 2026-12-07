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


(* Proofs of the statements of FlambdaTypingEnvCodeAgeCommuteSpec.v.
   Nothing here needs review.

   Neither [Typing_env.add_variable_definition] nor
   [Typing_env.add_alias] reads the code age relation of its
   environment, and each puts that relation in the environment that it
   answers; so both sides of each law at [with_code_age_relation] are
   one record. The laws at [add_to_code_age_relation] follow from
   those, since the relation of the environment that either function
   answers is that of its argument. Two environments that differ only
   in their relations have the same types of names and the same
   aliases, which are what [typing_env_mentions] reads. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaContainerTypesSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar FlambdaBindingTime
  FlambdaTypeRenameSpec FlambdaEnvAliases FlambdaCodeAgeRelation
  FlambdaTypingEnv FlambdaTypingEnvSpec FlambdaTypingEnvCodeAgeSpec
  FlambdaTypingEnvCodeAgeProofs FlambdaTypingEnvCodeAgeCommuteSpec.
Import ListNotations.

(* ======================================================================== *)
(* A variable defined                                                       *)
(* ======================================================================== *)

Theorem add_variable_definition_with_code_age_relation :
  add_variable_definition_with_code_age_relation_statement.
Proof. intros tenv rel var kind name_mode. reflexivity. Qed.

Theorem add_variable_definition_add_to_code_age_relation :
  add_variable_definition_add_to_code_age_relation_statement.
Proof.
  intros tenv new_code_id old_code_id var kind name_mode.
  pose proof (code_age_relation_kept tenv) as Hkept. cbv zeta in Hkept.
  destruct Hkept as (_ & _ & _ & _ & _ & _ & Hvar & _).
  unfold Typing_env.add_to_code_age_relation. cbv zeta.
  rewrite add_variable_definition_with_code_age_relation.
  rewrite (Hvar var kind name_mode). reflexivity.
Qed.

(* ======================================================================== *)
(* An alias added                                                           *)
(* ======================================================================== *)

(* [Typing_env.aliases_add] does not read the code age relation. *)
Lemma aliases_add_with_code_age_relation (tenv : Typing_env.t)
    (rel : Code_age_relation.t)
    (canonical_element1 canonical_element2 : simple) :
  Typing_env.aliases_add (Typing_env.with_code_age_relation tenv rel)
    canonical_element1 canonical_element2
  = Typing_env.aliases_add tenv canonical_element1 canonical_element2.
Proof. reflexivity. Qed.

Theorem add_alias_with_code_age_relation :
  add_alias_with_code_age_relation_statement.
Proof.
  intros tenv rel canonical_element1 canonical_element2.
  unfold Typing_env.add_alias.
  rewrite aliases_add_with_code_age_relation.
  destruct
    (Typing_env.aliases_add tenv canonical_element1 canonical_element2)
    as [[result | ] | ]; reflexivity.
Qed.

Theorem add_alias_add_to_code_age_relation :
  add_alias_add_to_code_age_relation_statement.
Proof.
  intros tenv new_code_id old_code_id canonical_element1 canonical_element2.
  pose proof (code_age_relation_kept tenv) as Hkept. cbv zeta in Hkept.
  destruct Hkept as
    (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Halias & _).
  unfold Typing_env.add_to_code_age_relation. cbv zeta.
  rewrite add_alias_with_code_age_relation.
  destruct (Typing_env.add_alias tenv canonical_element1 canonical_element2)
    as [[ | result | ] | ] eqn:Hadd; try reflexivity.
  pose proof (Halias canonical_element1 canonical_element2 result Hadd)
    as Hrel.
  destruct result as [canonical demoted [defined_symbols rel prev_levels
    current_level just_after_level next_binding_time min_binding_time
    is_bottom]].
  simpl in Hrel. subst rel. reflexivity.
Qed.

(* ======================================================================== *)
(* The variables that an environment mentions                               *)
(* ======================================================================== *)

Theorem same_but_code_age_relation_mentions :
  same_but_code_age_relation_mentions_statement.
Proof.
  intros tenv tenv' x Hsame.
  destruct (same_but_code_age_relation_reads tenv tenv' Hsame)
    as (Hnames & Haliases & _).
  unfold typing_env_mentions. rewrite Hnames, Haliases. reflexivity.
Qed.

Theorem add_to_code_age_relation_mentions :
  add_to_code_age_relation_mentions_statement.
Proof.
  intros tenv new_code_id old_code_id x.
  apply same_but_code_age_relation_mentions.
  apply add_to_code_age_relation_same_but.
Qed.
