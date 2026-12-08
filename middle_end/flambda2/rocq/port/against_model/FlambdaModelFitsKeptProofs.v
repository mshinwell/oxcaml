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


(* The proofs of the statements of FlambdaModelFitsKeptSpec.v. Nothing
   here needs review but that each theorem has the statement of its
   name. This file names the model only, and it moves to the model
   with its Spec file. Nothing is assumed.

   Where the proofs come from. Each is an application, by name, of
   theorems and lemmas of the model, and nothing else:
   - the first, of FlambdaMeetEnvProofs.add_variable_definition_keeps
     at [Meet_env.create] of the environment;
   - the second, of the lemma FlambdaMeetEnvProofs.replace_equation_fits;
   - the third, of the lemma FlambdaMeetEnvProofs.add_alias_fits;
   - the fourth, of FlambdaMeetKeepsProofs.typing_env_functions_keep
     with FlambdaMeetKeepsProofs.meet_expanded_head_repaired_keeps and
     FlambdaJoinMeetFitsProofs.model_join_scoped_envs_keeps_outright.
   Those three files have the head of this one. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList OxCamlOption.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaContainerTypesSpec
  FlambdaSemanticsSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar FlambdaBindingTime
  FlambdaEnvAliases FlambdaEnvAliasesSpec FlambdaTypingEnv
  FlambdaTypingEnvSpec FlambdaTypingEnvInvariantSpec
  FlambdaTypingEnvKindedSpec FlambdaMeetGrammar FlambdaExpandHead
  FlambdaMeetEnv FlambdaMeet FlambdaMeetSpec FlambdaMeetEnvSpec
  FlambdaMeetEnvProofs FlambdaMeetKeepsSpec FlambdaMeetKeepsProofs
  FlambdaJoinEnv FlambdaJoinTypes FlambdaJoinMeet FlambdaJoinMeetSpec
  FlambdaJoinMeetFitsSpec FlambdaJoinMeetFitsProofs.
From SimplifyAgainstModel Require Import FlambdaModelFitsKeptSpec.
Import ListNotations.

Theorem defined_variable_fits : defined_variable_fits_statement.
Proof.
  intros tenv x kind name_mode Hfits Hfresh.
  exact (proj2 (add_variable_definition_keeps (Meet_env.create tenv) x kind
                  name_mode Hfits Hfresh)).
Qed.

Theorem replaced_equation_fits : replaced_equation_fits_statement.
Proof.
  intros tenv n ty Hfits Hty Hkind Halias Hunknown Hbottom.
  exact (replace_equation_fits tenv n ty (proj1 Hfits) Hkind Hfits Hty Halias
           Hunknown Hbottom).
Qed.

Theorem added_alias_fits : added_alias_fits_statement.
Proof.
  intros tenv c1 c2 result kind Hfits Hc1 Hc2 Hm1 Hm2 Hk1 Hk2 Hadd.
  exact (add_alias_fits tenv c1 c2 result Hadd kind Hfits Hc1 Hc2 Hm1 Hm2 Hk1
           Hk2).
Qed.

Theorem model_add_equation_kept : model_add_equation_kept_statement.
Proof.
  intros join_choices join_depth join_fuel fuel tenv tenv' n ty Hfits Hty
    Hkind Hadd.
  exact (proj1
           (typing_env_functions_keep _ repaired_choices fuel
              (meet_expanded_head_repaired_keeps _ fuel
                 (model_join_scoped_envs_keeps_outright join_choices
                    join_depth join_fuel)))
           tenv tenv' n ty Hfits Hty Hkind Hadd).
Qed.
