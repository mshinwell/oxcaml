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
   statements of SimplifyLetWitnessSpec.v. Nothing here needs review
   but that each theorem has the statement of its name. Nothing is
   assumed in this file, and no statement of it is under a claim
   about the compiler. This file follows no file of the compiler.

   The way. The opening: the rule of the model for the variable of a
   [Let] ([Alpha_let]), with the renaming that exchanges the two
   variables; the body has no code, and its one free variable is the
   variable of the [Let]. The reading of the uses: it is defined on
   the record of the uses. The environment: the model's
   [let_starts_declared] at the property with a list kept, which
   follows by [within_all_follows] from [good_always_follows]; the
   lemma [one_variable_fits] of SimplifyBindsWitnessProofs.v; what the
   model's definition of a variable keeps
   ([add_variable_definition_keeps], with three lemmas of
   types/meet/FlambdaMeetEnvProofs.v that read it of the typing
   environments); and the lemma [defined_keeps_terms] of
   SimplifyBindingTermsProofs.v. The relation: each premise asks
   [True] of what a call returns. *)

From Stdlib Require Import ZArith List.
From SimplifyPort Require Import Port_monad Kit_laws.
From SimplifyPort.decl Require Continuation Downwards_acc.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaValueSpec FlambdaSemanticsSpec.
From OxCamlFlambda2 Require FlambdaNominalSpec FlambdaAlphaSpec
  FlambdaFreshBindersSpec.
From OxCamlFlambda2Types Require Import FlambdaBindingTime
  FlambdaTypeGrammar FlambdaTypingEnv FlambdaMeetSpec FlambdaMeetKeepsSpec
  FlambdaMeetEnv FlambdaMeetEnvSpec FlambdaMeetEnvProofs.
From SimplifyPortAgainstModel Require Import
  FlambdaPortIntArithInvalidProofs FlambdaModelExitsSpec
  FlambdaModelExitsProofs SimplifyBindsWitnessSpec
  SimplifyBindsWitnessProofs SimplifyBindingTermsProofs SimplifyLetDownSpec
  SimplifyLetWitnessSpec.
Import ListNotations.

Theorem opening_of_a_let : opening_of_a_let_statement.
Proof.
  intros kind d k.
  apply
    (FlambdaAlphaSpec.Alpha_let
       (FlambdaFreshBindersSpec.swap_variable stored_variable shown_variable)
       stored_variable kind d (body_on k stored_variable)).
  - reflexivity.
  - split; intros name Hin; [cbn in Hin; discriminate Hin | reflexivity].
Qed.

Theorem uses_read_reads_the_record : uses_read_reads_the_record_statement.
Proof.
  intros R X dacc dacc' Hcue k uses Huses. unfold uses_read in *.
  rewrite <- Hcue. exact Huses.
Qed.

(* The environment with the one variable defined keeps the one that
   knows nothing. *)
Lemma one_variable_kept : typing_env_kept Typing_env.create one_variable_env.
Proof.
  destruct
    (add_variable_definition_keeps (Meet_env.create Typing_env.create)
       known_variable Value Name_mode.normal create_fits eq_refl)
    as [Hextends _].
  pose proof (meet_env_extends_tenv _ _ Hextends) as Htenv.
  split; [exact one_variable_fits | ].
  split; [intros ty Hty; exact (tenv_extends_type_fits _ _ ty Htenv Hty) | ].
  split; [exact (proj1 (proj2 (proj2 (proj2 (proj2 Htenv))))) | ].
  intros n Hn. exact (tenv_extends_mem _ _ n Htenv Hn).
Qed.

Theorem after_a_let : after_a_let_statement.
Proof.
  intros d. split; [ | split; [exact one_variable_kept | ]].
  - intros outers Hknown.
    apply let_starts_declared; [reflexivity | reflexivity | ].
    apply
      (within_all_follows good_always good_always outers Typing_env.create
         known_variable Value d _ Hknown);
      [reflexivity | ].
    apply good_always_follows.
  - exact (defined_keeps_terms Typing_env.create known_variable Value eq_refl).
Qed.

Theorem kept_can_hold : kept_can_hold_statement.
Proof.
  intros X.
  split; [intros dacc; exact I | ].
  split; [intros d1 d2 d3 _ _; exact I | ].
  split.
  { intros dacc. apply if_returns_any. intros cleared dacc1 _.
    apply if_returns_any. intros dacc2 flow. apply if_returns_any.
    intros dacc3. exact I. }
  split; [intros dacc x ty; apply if_returns_any; intros dacc'; exact I | ].
  split; [intros dacc f _; apply if_returns_any; intros dacc'; exact I | ].
  intros dacc bound_to dbg. apply if_returns_any. intros dacc'. exact I.
Qed.
