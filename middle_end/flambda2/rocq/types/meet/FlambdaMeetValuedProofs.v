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

(* Proofs of the statements of FlambdaMeetValuedSpec.v. Nothing here
   needs review. The proofs of the files of the contract are read at
   the precise relation ([precise_validity], FlambdaMeetValidity.v). *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList OxCamlOption.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaContainerTypesSpec
  FlambdaSemanticsSpec FlambdaClosuresSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaTypingEnv FlambdaTypingEnvSpec
  FlambdaMeetGrammar FlambdaExpandHead FlambdaMeetEnv FlambdaMeet
  FlambdaMeetSpec FlambdaMeetStepsSpec FlambdaMeetEnvSpec
  FlambdaMeetEnvProofs FlambdaMeetFuelSpec FlambdaMeetFuelProofs
  FlambdaMeetClosuresSpec FlambdaMeetClosuresProofs FlambdaMeetExamplesSpec
  FlambdaMeetExamplesProofs FlambdaMeetValuedSpec FlambdaMeetValuedLaws
  FlambdaMeetValidity.
Import ListNotations.

Theorem keeps_precisely_gives : keeps_precisely_gives_statement.
Proof. exact precisely_gives. Qed.

(* ======================================================================== *)
(* The contracts, with the relation as a parameter                          *)
(* ======================================================================== *)

Theorem sound_with_valued_is_sound : sound_with_valued_is_sound_statement.
Proof. intros meet_head. reflexivity. Qed.

Theorem join_with_valued_is_sound : join_with_valued_is_sound_statement.
Proof. intros join. reflexivity. Qed.

Theorem added_with_valued_is_added : added_with_valued_is_added_statement.
Proof. intros statics valuation menv menv'. reflexivity. Qed.

(* At the precise relation, the definitions that FlambdaMeetValidity.v
   makes are the precise contracts. *)
Lemma meet_expanded_head_sound_at_precise (meet_head : meet_expanded_head) :
  meet_expanded_head_sound_for (V := precise_validity) meet_head
  = meet_expanded_head_precise meet_head.
Proof. reflexivity. Qed.

Lemma join_scoped_envs_sound_at_precise (join : join_scoped_envs) :
  join_scoped_envs_sound_for (V := precise_validity) join
  = join_scoped_envs_precise join.
Proof. reflexivity. Qed.

Lemma meet_env_added_at_precise (statics : static_env) (valuation : env)
    (menv menv' : Meet_env.t) :
  meet_env_added_for (V := precise_validity) statics valuation menv menv'
  = meet_env_added_precisely statics valuation menv menv'.
Proof. reflexivity. Qed.

(* ======================================================================== *)
(* The precise contracts                                                    *)
(* ======================================================================== *)

Theorem meet_precise_gives_sound : meet_precise_gives_sound_statement.
Proof.
  intros meet_head Hprecise statics valuation menv expanded1 expanded2 v
    result tenv Hinputs Hstatics Hsatisfied Hv1 Hv2 Hmeet.
  destruct (Hprecise statics valuation menv expanded1 expanded2 v result
              Hinputs Hstatics Hsatisfied Hv1 Hv2 Hmeet)
    as (r & menv' & valuation' & Hresult & Hextended & Hsatisfied' & Hanswer
        & Hkeeps).
  exists r, menv', valuation'. split; [ exact Hresult | ].
  split; [ exact Hextended | ]. split; [ exact Hsatisfied' | ].
  split; [ exact Hanswer | ].
  exact (precisely_gives _ _ _ _ Hkeeps).
Qed.

Theorem meet_to_prove_precise : meet_to_prove_precise_statement.
Proof.
  intros join fuel Hjoin.
  exact (@meet_expanded_head_fuel_ok_for precise_validity join
           repaired_choices eq_refl
           (fun mh Hkeeps Hsound _ =>
              @value_heads_of_join_for precise_validity join mh Hjoin Hkeeps
                Hsound)
           fuel).
Qed.

Theorem forgetful_join_precise : forgetful_join_precise_statement.
Proof.
  intros meet_head initial_env result scoped_envs initial_tenv Hprecise
    Hkeeps Hfits Hscoped Hagree Hjoin.
  destruct (forgetful_join_sound meet_head initial_env result scoped_envs
              (meet_precise_gives_sound meet_head Hprecise) Hkeeps Hfits
              Hscoped Hagree Hjoin)
    as [_ Hrest].
  split; [ | exact Hrest ].
  injection Hjoin as <-.
  intros scoped_env statics valuation Hin _ Hinitial Hscoped_env _.
  exists valuation. split; [ intros x _; reflexivity | ].
  split; [ exact Hinitial | apply precisely_refl ].
Qed.

Theorem meet_with_forgetful_precise : meet_with_forgetful_precise_statement.
Proof.
  intros fuel.
  exact (proj2 (meet_to_prove_precise forgetful_join fuel
                  forgetful_join_precise)).
Qed.

Theorem add_equation_precise : add_equation_precise_statement.
Proof. exact (@meet_env_add_equation_sound_for precise_validity). Qed.

Theorem add_env_extension_precise : add_env_extension_precise_statement.
Proof. exact (@meet_env_add_env_extension_sound_for precise_validity). Qed.
