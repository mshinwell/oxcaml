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


(* The proofs of the statements of FlambdaModelArgumentFitsSpec.v.
   Nothing here needs review but that each theorem has the statement
   of its name. This file names the model only, and it moves to the
   model with its Spec file. Nothing is assumed. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList OxCamlOption.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaContainerTypesSpec
  FlambdaContainerTypesProofs.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeWellFormedSpec FlambdaBindingTime FlambdaEnvAliases
  FlambdaEnvAliasesSpec FlambdaEnvAliasesProofs FlambdaTypingEnv
  FlambdaTypingEnvSpec FlambdaTypingEnvInvariantSpec
  FlambdaTypingEnvInvariantProofs FlambdaTypingEnvKindedSpec
  FlambdaTypingEnvRefinementSpec FlambdaMeetSpec FlambdaMeetEnvProofs
  FlambdaSimplifyPrimitivesSpec FlambdaSimplifySwitchSpec
  FlambdaSimplifySwitchProofs.
From SimplifyAgainstModel Require Import FlambdaModelPrimitiveRunsSpec
  FlambdaModelArgumentFitsSpec.
Import ListNotations.

(* A [Simple] that the environment has at a name mode, it has. *)
Lemma mem_simple_at_mode (tenv : Typing_env.t) (mode : Name_mode.t)
    (s : simple) :
  Typing_env.mem_simple (Some mode) tenv s = true ->
  Typing_env.mem_simple None tenv s = true.
Proof.
  destruct s as [x | sym | c]; cbn [Typing_env.mem_simple];
    [ | intros H; exact H | reflexivity ].
  unfold Typing_env.mem.
  destruct (Keyed.lookup name_eqb (Name_var x)
              (Typing_env.names_to_types tenv))
    as [[ty btm] | ]; [ reflexivity | discriminate ].
Qed.

(* The type that the environment answers for a [Simple] that may occur
   in terms is the alias type of the canonical element at a kind of
   the [Simple]; the environment has the canonical element, at that
   kind. *)
Lemma answer_kinded (tenv : Typing_env.t) (a canonical : simple)
    (ty : flambda_type) :
  typing_env_well_formed tenv = true ->
  aliases_kinded tenv ->
  Typing_env.mem_simple (Some Name_mode.normal) tenv a = true ->
  Typing_env.type_simple_in_term_exn tenv (Some Name_mode.normal) a
  = Some (Some (ty, canonical)) ->
  ∃ k : flambda_kind,
    ty = alias_type_of k canonical
    ∧ simple_of_kind tenv a k
    ∧ simple_of_kind tenv canonical k
    ∧ Typing_env.mem_simple None tenv canonical = true.
Proof.
  intros Hwf Hkinded Hmem Htype.
  destruct (type_simple_in_term_exn_answer tenv _ a canonical ty Htype)
    as [k [name_mode [min_mode [Hkind [-> Hcanonical]]]]].
  exists k. split; [ reflexivity | ]. split; [ exact Hkind | ].
  pose proof (proj1 (typing_env_well_formed_iff tenv) Hwf) as Hconditions.
  destruct Hconditions as [_ [_ [Hconsistent _]]].
  pose proof (canonical_at_mode_aliased _ _ _ _ _ _ _ _ _ Hconsistent
                Hcanonical) as Haliased.
  assert (Hknown : Typing_env.mem_simple None tenv canonical = true).
  { destruct (simple_equal canonical a) eqn:Hequal.
    - apply simple_equal_decides_equality in Hequal. subst canonical.
      exact (mem_simple_at_mode tenv Name_mode.normal a Hmem).
    - assert (Hne : canonical <> a).
      { intros Heq. apply simple_equal_decides_equality in Heq.
        congruence. }
      destruct canonical as [x | sym | c]; [ | | reflexivity ].
      + exact (well_formed_mentioned_known tenv _ Hwf
                 (aliased_mentioned _ _ _ (Name_var x) Haliased Hne eq_refl)).
      + exact (well_formed_mentioned_known tenv _ Hwf
                 (aliased_mentioned _ _ _ (Name_symbol sym) Haliased Hne
                    eq_refl)). }
  destruct (mem_simple_of_some_kind tenv canonical Hknown) as [k' Hk'].
  rewrite <- (Hkinded canonical a k' k Haliased Hk' Hkind).
  split; assumption.
Qed.

Theorem argument_typed_kinded : argument_typed_kinded_statement.
Proof.
  intros tenv arg ty Hwf Hkinded [a [[Hmem [canonical Htype]] Hwhich]].
  destruct (answer_kinded tenv a canonical ty Hwf Hkinded Hmem Htype)
    as [k [-> [Hka [Hkc Hknown]]]].
  rewrite kind_alias_type_of.
  assert (Harg :
    simple_of_kind tenv arg k
    ∧ Typing_env.mem_simple None tenv arg = true).
  { destruct Hwhich as [<- | [_ [ty' Htype']]].
    - split; [ exact Hka | ].
      exact (mem_simple_at_mode tenv Name_mode.normal a Hmem).
    - rewrite Htype in Htype'. injection Htype' as _ <-.
      split; assumption. }
  destruct Harg as [Hkarg Hmemarg].
  split; [ exact Hkarg | ].
  split; apply type_fits_alias; assumption.
Qed.

Theorem typing_env_fits_kinded : typing_env_fits_kinded_statement.
Proof.
  intros tenv [[Hwf _] [_ [[_ [Hkinded _]] _]]].
  split; [ exact Hwf | exact Hkinded ].
Qed.

Theorem argument_typed_fits : argument_typed_fits_statement.
Proof.
  intros tenv arg ty Hfits Hty.
  destruct (typing_env_fits_kinded tenv Hfits) as [Hwf Hkinded].
  exact (argument_typed_kinded tenv arg ty Hwf Hkinded Hty).
Qed.
