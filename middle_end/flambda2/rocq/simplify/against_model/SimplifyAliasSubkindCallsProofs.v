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


(* THE PROOFS OF THE FOUR STATEMENTS OF SimplifyAliasSubkindCallsSpec.v.
   Each opens the forms ([glater_ok], [gif_returns_ok], [gwp]) and
   takes the cases of the run of the call. From a group to a premise:
   the field is used at the state of the call. The converses: the
   premise is taken at the state of the call itself, which stays to
   itself. The proofs repeat those of [gmeet_claims_give_calls] and
   [gmeet_calls_give_claims] (SimplifyMeetClaimsCallsProofs.v) at
   these fields.

   No function of the compiler is transcribed in this file. *)

From Stdlib Require Import ZArith Bool List.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar FlambdaTypingEnv.
From SimplifyPort Require Import Port_monad.
From SimplifyPort.decl Require Or_bottom.
From SimplifyPortAgainstModel Require Import SimplifyMachineSpec
  SimplifyCodesSpec SimplifyMachineReadingsSpec SimplifyEquationClaimsSpec
  SimplifyEnvironmentsMachineSpec SimplifyAliasSubkindCallsSpec.

Theorem gmeet_kept_claims_give_alias_left_calls : gmeet_kept_claims_give_alias_left_calls_statement.
Proof.
  intros O El_o O1 El_o1 MC St te_c ty_c Dacc Smp BVar Rs meet H te ty1 ty2
    s0 k s Hok _ Hheld.
  pose proof (g_meet_alias_left _ _ _ _ _ _ _ _ _ _ H) as Ht.
  generalize (fun tenv t1 t2 => Ht te ty1 ty2 tenv t1 t2 k s Hok Hheld).
  unfold gwp.
  destruct (m_run MC _ (meet te ty1 ty2) k s) as [answer s' | e s' | ];
    [ | intros _; exact I | intros _; exact I].
  intros Hw tenv t1 t2 Hasked s_m ty te' Hal Hmem Ha.
  exact (Hw tenv t1 t2 Hasked s_m ty te' Hal Hmem Ha).
Qed.

Theorem gmeet_alias_left_calls_give_field : gmeet_alias_left_calls_give_field_statement.
Proof.
  intros O El_o O1 El_o1 MC St te_c ty_c Dacc Smp BVar Rs meet Hrefl H te
    ty1 ty2 tenv t1 t2 k s Hok Hheld.
  generalize (H te ty1 ty2 s k s Hok (Hrefl s) Hheld). unfold gwp.
  destruct (m_run MC _ (meet te ty1 ty2) k s) as [answer s' | e s' | ];
    [ | intros _; exact I | intros _; exact I].
  intros W Hasked s_m ty te' Hal Hmem Ha.
  exact (W tenv t1 t2 Hasked s_m ty te' Hal Hmem Ha).
Qed.

Theorem gsubkind_claims_give_calls : gsubkind_claims_give_calls_statement.
Proof.
  intros O El_o O1 El_o1 MC St am_c mw_c ks_c Dacc Te Ty Smp BVar Rs
    subkind_of mw64 unknown_with_subkind [H] alloc_mode ks s0 k s Hok _
    Hheld.
  generalize (fun k0 sk Hks => H alloc_mode ks k0 sk Hks k s Hok Hheld).
  unfold gwp.
  destruct (m_run MC _ (unknown_with_subkind alloc_mode mw64 ks) k s)
    as [ty s' | e s' | ]; [ | intros _; exact I | intros _; exact I].
  intros Hw k0 sk Hks. exact (Hw k0 sk Hks).
Qed.

Theorem gsubkind_calls_give_claims : gsubkind_calls_give_claims_statement.
Proof.
  intros O El_o O1 El_o1 MC St am_c mw_c ks_c Dacc Te Ty Smp BVar Rs
    subkind_of mw64 unknown_with_subkind Hrefl H.
  constructor. intros alloc_mode ks k0 sk Hks k s Hok Hheld.
  generalize (H alloc_mode ks s k s Hok (Hrefl s) Hheld). unfold gwp.
  destruct (m_run MC _ (unknown_with_subkind alloc_mode mw64 ks) k s)
    as [ty s' | e s' | ]; [ | intros _; exact I | intros _; exact I].
  intros W. exact (W k0 sk Hks).
Qed.

Print Assumptions gmeet_kept_claims_give_alias_left_calls.
Print Assumptions gmeet_alias_left_calls_give_field.
Print Assumptions gsubkind_claims_give_calls.
Print Assumptions gsubkind_calls_give_claims.
