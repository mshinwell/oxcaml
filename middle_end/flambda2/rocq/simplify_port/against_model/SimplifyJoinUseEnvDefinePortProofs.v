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



(* THE THREE STATEMENTS OF
   SimplifyJoinUseEnvDefinePortSpec.v, PROVED. Nothing here needs
   review but that each theorem has the statement of its name.
   NOTHING IS ASSUMED IN THIS FILE.
   - [use_definition_gives_premise]: the last part of the groups of
     the premise with the definition is the laws and the claims of
     the definition of the parameters; THE THEOREM OF THAT UNIT
     ([define_params_gives]) gives the owed statement from them; the
     statement over a machine ([guse_definition_gives_premise]), at
     the machine of the text, then gives the caller's premise of
     before.
   - [use_env_with_definition]: the caller's theorem
     ([use_env_machine]) at that premise.
   - [use_env_text_with_definition]: the caller's theorem from the
     claim of text itself ([use_env_text]) at that premise.

   This file follows no file of the compiler. *)

From Stdlib Require Import ZArith List.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaMapSpec FlambdaValueSpec FlambdaSemanticsSpec FlambdaClosuresSpec
  FlambdaSubkindSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaBindingTime FlambdaTypingEnv
  FlambdaTypingEnvSpec FlambdaMeetSpec FlambdaMeetKeepsSpec.
From SimplifyPort Require Import Port_monad Kit_laws.
From SimplifyPortAgainstModel Require Import SimplifyMachineSpec
  SimplifyCodesSpec SimplifyCodesDecl SimplifyStatesSpec SimplifyReachedSpec
  SimplifyTextCallsSpec SimplifyExprStateLawsSpec
  SimplifyJoinUseEnvPremiseSpec SimplifyJoinUseEnvTextsSpec
  SimplifyJoinUseEnvPortSpec SimplifyJoinUseEnvPortProofs
  SimplifyJoinDefineMachineSpec SimplifyJoinDefineStatesSpec
  SimplifyJoinDefineStatesProofs SimplifyJoinUseEnvDefinePremiseSpec
  SimplifyJoinUseEnvDefinePremiseLemmas SimplifyJoinUseEnvDefinePortSpec.
Import ListNotations.

(* The statement over a machine, at the machine of the text. *)
Lemma port_use_definition_gives (St : states) (Rs : ocaml_state -> readings)
    (X : expr_readings) (Xs : ocaml_state -> expr_readings)
    (J : join_readings) (Dv Dn : Type)
    (tv : table_view SimplifyPort.decl.Variable_.t Dv)
    (vr : Dv -> variable -> Prop)
    (tnm : table_view SimplifyPort.decl.Name.t Dn)
    (nmr : Dn -> name -> Prop)
    (Vs : ocaml_state -> SimplifyPort.decl.Variable_.t -> variable) :
  port_use_definition_gives_statement St Rs X Xs J tv vr tnm nmr Vs.
Proof. apply guse_definition_gives_premise. Qed.

Theorem use_definition_gives_premise : use_definition_gives_premise_statement.
Proof.
  intros starts Rs X Xs J Dv Dn tv vr tnm nmr Vs replay params' use tenv_use
    args params kinds s Hprem.
  pose proof Hprem as ((_ & _ & _ & _ & G) & _).
  exact
    (port_use_definition_gives (record_states starts) Rs X Xs J Dv Dn tv vr
       tnm nmr Vs
       (define_params_gives starts Rs X Xs J Dv Dn tv vr tnm nmr Vs G)
       replay params' use tenv_use args params kinds s Hprem).
Qed.

Theorem use_env_with_definition : use_env_with_definition_statement.
Proof.
  intros starts Rs X Xs J Dv Dn tv vr tnm nmr Vs good Hgood replay
    is_recursive params' use tenv_use args params kinds n s [HM Hprem].
  exact
    (use_env_machine starts Rs X Xs J Dv Dn tv vr tnm nmr good Hgood replay
       is_recursive params' use tenv_use args params kinds n s
       (conj HM
          (use_definition_gives_premise starts Rs X Xs J Dv Dn tv vr tnm nmr
             Vs replay params' use tenv_use args params kinds s Hprem))).
Qed.

Theorem use_env_text_with_definition : use_env_text_with_definition_statement.
Proof.
  intros starts Rs X Xs Us Ws J Dv Dn tv vr tnm nmr Vs good EL Htext Hgood
    replay is_recursive params' use tenv_use args params kinds n s Hprem.
  exact
    (use_env_text starts Rs X Xs Us Ws J Dv Dn tv vr tnm nmr good EL Htext
       Hgood replay is_recursive params' use tenv_use args params kinds n s
       (use_definition_gives_premise starts Rs X Xs J Dv Dn tv vr tnm nmr Vs
          replay params' use tenv_use args params kinds s Hprem)).
Qed.
