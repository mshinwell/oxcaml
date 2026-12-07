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


(* The proofs of the statements of FlambdaModelArgumentInTermsSpec.v.
   Nothing here needs review but that each theorem has the statement
   of its name. This file names the model only, and it moves to the
   model with its Spec file. Nothing is assumed.

   Where the proofs come from. The case of a variable is the model's
   FlambdaSimplifyProjectionsProofs.argument_type_in_scope, which is
   used and not written again. The case of a symbol follows the proof
   of the model's
   FlambdaTypingEnvInvariantProofs.get_canonical_simple_bound, as
   [answer_kinded] of FlambdaModelArgumentFitsProofs.v does. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList OxCamlOption.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaContainerTypesSpec FlambdaContainerTypesProofs.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar FlambdaBindingTime
  FlambdaEnvAliases FlambdaEnvAliasesSpec FlambdaEnvAliasesProofs
  FlambdaTypingEnv FlambdaTypingEnvSpec FlambdaTypingEnvProofs
  FlambdaTypingEnvInvariantSpec FlambdaTypingEnvInvariantProofs
  FlambdaTypingEnvRefinementSpec FlambdaMeetSpec FlambdaMeetEnvProofs
  FlambdaSimplifyPrimitivesSpec FlambdaSimplifyProjectionsSpec
  FlambdaSimplifyProjectionsProofs FlambdaSimplifySwitchSpec
  FlambdaSimplifySwitchProofs.
From SimplifyAgainstModel Require Import FlambdaModelPrimitiveRunsSpec
  FlambdaModelArgumentInTermsSpec.
Import ListNotations.

(* The alias type of a variable has the variable free. *)
Lemma alias_type_of_variable_free (kind : flambda_kind) (y : variable) :
  y ∈ free_variables (alias_type_of kind (Var y)).
Proof. destruct kind as [ | [] | | ]; cbn; left; reflexivity. Qed.

(* The canonical element that the environment answers at the normal
   name mode for a [Simple] that may occur in terms, where it is a
   variable, may occur in terms. Nothing is asked of the environment:
   it is [argument_type_in_scope] of the model. *)
Lemma answer_variable_in_scope (tenv : Typing_env.t) (a : simple)
    (y : variable) (ty : flambda_type) :
  Typing_env.mem_simple (Some Name_mode.normal) tenv a = true ->
  Typing_env.type_simple_in_term_exn tenv (Some Name_mode.normal) a
  = Some (Some (ty, Var y)) ->
  in_scope_in_terms tenv y.
Proof.
  intros Hmem Htype.
  destruct (type_simple_in_term_alias tenv _ a (Var y) ty Htype)
    as [kind Hty].
  apply (argument_type_in_scope tenv a ty y).
  - split; [ exact Hmem | exists (Var y); exact Htype ].
  - rewrite Hty. apply alias_type_of_variable_free.
Qed.

(* The canonical element, whatever it is. Well-formedness is used for a
   symbol only. *)
Lemma answer_may_occur (tenv : Typing_env.t) (a canonical : simple)
    (ty : flambda_type) :
  typing_env_well_formed tenv = true ->
  Typing_env.mem_simple (Some Name_mode.normal) tenv a = true ->
  Typing_env.type_simple_in_term_exn tenv (Some Name_mode.normal) a
  = Some (Some (ty, canonical)) ->
  Typing_env.mem_simple (Some Name_mode.normal) tenv canonical = true.
Proof.
  intros Hwf Hmem Htype.
  destruct canonical as [y | sym | c]; [ | | reflexivity ].
  - exact (answer_variable_in_scope tenv a y ty Hmem Htype).
  - destruct (simple_equal (Symbol sym) a) eqn:Hequal.
    { apply simple_equal_decides_equality in Hequal. subst a. exact Hmem. }
    assert (Hne : Symbol sym <> a).
    { intros Heq. apply simple_equal_decides_equality in Heq. congruence. }
    destruct (type_simple_in_term_exn_answer tenv _ a (Symbol sym) ty Htype)
      as [k [name_mode [min_mode [_ [_ Hcanonical]]]]].
    pose proof (proj1 (typing_env_well_formed_iff tenv) Hwf) as Hconditions.
    destruct Hconditions as [_ [_ [Hconsistent _]]].
    pose proof (canonical_at_mode_aliased _ _ _ _ _ _ _ _ _ Hconsistent
                  Hcanonical) as Haliased.
    exact (well_formed_mentioned_known tenv _ Hwf
             (aliased_mentioned _ _ _ (Name_symbol sym) Haliased Hne
                eq_refl)).
Qed.

Theorem canonical_may_occur : canonical_may_occur_statement.
Proof.
  intros tenv s canonical Hwf [Hmem [ty Htype]].
  exact (answer_may_occur tenv s canonical ty Hwf Hmem Htype).
Qed.

Theorem argument_typed_may_occur : argument_typed_may_occur_statement.
Proof.
  intros tenv arg ty Hwf [a [[Hmem _] Hwhich]].
  destruct Hwhich as [<- | Hcanonical]; [ exact Hmem | ].
  exact (canonical_may_occur tenv a arg Hwf Hcanonical).
Qed.

Theorem argument_typed_fits_may_occur : argument_typed_fits_may_occur_statement.
Proof.
  intros tenv arg ty [[Hwf _] _] Hty.
  exact (argument_typed_may_occur tenv arg ty Hwf Hty).
Qed.

Theorem argument_typed_alias_in_scope : argument_typed_alias_in_scope_statement.
Proof.
  intros tenv arg ty kind y [a [[Hmem _] Hwhich]] Hin.
  apply free_variables_alias_type_of in Hin. subst arg.
  destruct Hwhich as [Heq | [_ [ty' Htype']]].
  - rewrite Heq in Hmem. exact Hmem.
  - exact (answer_variable_in_scope tenv a y ty' Hmem Htype').
Qed.

Theorem argument_typed_type_in_scope : argument_typed_type_in_scope_statement.
Proof.
  intros tenv arg ty y [a [Ha _]] Hin.
  exact (argument_type_in_scope tenv a ty y Ha Hin).
Qed.
