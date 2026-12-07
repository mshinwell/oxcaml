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

(* The proof of the statement of FlambdaModelMeetCarriedValuedSpec.v.
   This file is to be reviewed whole: three lemmas and the theorem.
   Nothing is assumed.

   THE WAY. Two parts of [meet_valued] are parts of the model's
   [carried_inputs] (FlambdaJoinMeetCarriedProofs.v). The three parts
   of the tags hold because [tag_names] of each type is the empty
   list: of the two types met by computation; of the types of the
   environment by a case on its five bindings, each of which a
   lookup may find ([keyed_lookup_snd_in], FlambdaContainerTypesProofs.v).

   This file follows no file of the compiler. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaContainerTypesSpec
  FlambdaContainerTypesProofs FlambdaValueSpec FlambdaSemanticsSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaBindingTime FlambdaTypingEnv
  FlambdaTypingEnvSpec FlambdaMeetGrammar FlambdaExpandHead FlambdaMeetEnv
  FlambdaMeet FlambdaMeetSpec FlambdaJoinMeet FlambdaJoinMeetCarriedSpec
  FlambdaJoinMeetCarriedProofs.
From SimplifyAgainstModel Require Import FlambdaModelTagsSpec
  SimplifyTypingEnvContractsSpec FlambdaModelMeetCarriedValuedSpec.
Import ListNotations.

Local Open Scope Z_scope.

(* A type with no name under a [Get_tag] relation: nothing is asked
   of a valuation. *)
Lemma no_tag_names (valuation : env) (t : flambda_type) :
  tag_names t = [] -> type_tags_of_blocks valuation t.
Proof. intros H x w Hx. rewrite H in Hx. destruct Hx. Qed.

(* The environment of the inputs: no type that it has for a name has
   a name under a [Get_tag] relation. *)
Lemma carried_env_tags (valuation : env) :
  tags_of_blocks valuation Carried.tenv.
Proof.
  intros n ty mode H.
  destruct (keyed_lookup_snd_in name_eqb n (ty, mode) _ H)
    as [bound [Hin _]].
  apply no_tag_names.
  vm_compute in Hin.
  repeat (destruct Hin as [Hin | Hin];
          [inversion Hin; subst; reflexivity | ]).
  destruct Hin.
Qed.

(* From the premises that the model proves of an input
   ([carried_premises]), where the second type met has no name under
   a [Get_tag] relation. *)
Lemma carried_valued_of (ty : flambda_type) (n : Z) :
  carried_premises ty n ->
  tag_names (Expanded_type.to_type (Carried.right ty)) = [] ->
  meet_valued empty_static_env (Carried.valuation n) Carried.tenv
    (Expanded_type.to_type Carried.left)
    (Expanded_type.to_type (Carried.right ty)).
Proof.
  intros [_ [Hst [Hsat _]]] Hr.
  split; [exact Hst | ].
  split; [exact Hsat | ].
  split; [apply carried_env_tags | ].
  split; apply no_tag_names; [reflexivity | exact Hr].
Qed.

Theorem carried_valued : carried_valued_statement.
Proof.
  split; apply carried_valued_of;
    [exact (proj1 carried_inputs) | reflexivity
    | exact (proj2 carried_inputs) | reflexivity].
Qed.
