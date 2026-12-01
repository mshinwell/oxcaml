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

(* The proofs of SimplifyTypesAddEquationPreservesSpec.v. *)

From Stdlib Require Import ZArith Bool List.
From SimplifyPort Require Import Port_monad.
From SimplifyPortAgainstModel Require Import SimplifyTypingEnvContractsSpec
  FlambdaPortIntArithInvalidProofs SimplifyTypesAddEquationPreservesSpec.
From OxCamlFlambda2Types Require Import FlambdaMeet FlambdaMeetKeepsSpec
  FlambdaMeetKeepsProofs FlambdaJoinMeetFitsSpec FlambdaJoinMeetFitsProofs.

Theorem types_add_equation_preserves_well_formed : types_add_equation_preserves_well_formed_statement.
Proof.
  intros R name_of join te nm ty n t Hjoin _ _ Hfits Hmodel.
  unfold equation_keeps.
  apply (if_returns_weaken _ _ _ Hmodel).
  intros te' Hanswer tenv tenv' Hte Hte'.
  destruct (Hanswer tenv tenv' Hte Hte') as [fuel Hadd].
  destruct (Hfits tenv Hte) as (Henv & Ht & Hkind).
  pose proof (meet_expanded_head_repaired_keeps join fuel Hjoin) as Hhead.
  exact (proj1 (typing_env_functions_keep join repaired_choices fuel Hhead)
           tenv tenv' n t Henv Ht Hkind Hadd).
Qed.

Theorem types_add_equation_preserves_well_formed_model_join : types_add_equation_preserves_well_formed_model_join_statement.
Proof.
  intros R name_of join_choices join_depth fuel te nm ty n t join.
  apply (types_add_equation_preserves_well_formed R name_of join).
  exact (model_join_scoped_envs_keeps_outright join_choices join_depth fuel).
Qed.
