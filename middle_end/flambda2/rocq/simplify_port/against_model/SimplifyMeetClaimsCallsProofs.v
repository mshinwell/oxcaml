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


(* THE PROOFS OF THE TWO STATEMENTS OF SimplifyMeetClaimsCallsSpec.v.
   [gmeet_claims_give_calls]: the group [gmeet_claims], by its two
   fields, gives the two premises on a call at each [s0]. The proof
   opens the forms ([glater_ok], [gwp]) and takes the cases of the
   run of the call, once for each field. It repeats the proof of
   [gmeet_all_give_terms_calls] (SimplifyTermsCallsProofs.v) at the
   fields [g_meet_ok] and [g_meet_bottom].
   [gmeet_calls_give_claims]: the same steps the other way; a premise
   is taken at the state of the call itself, which stays to itself.

   No function of the compiler is transcribed in this file. *)

From Stdlib Require Import ZArith Bool List.
From OxCamlFlambda2 Require Import FlambdaModel.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar FlambdaTypingEnv.
From SimplifyPort Require Import Port_monad.
From SimplifyPort.decl Require Or_bottom.
From SimplifyPortAgainstModel Require Import SimplifyMachineSpec
  SimplifyCodesSpec SimplifyMachineReadingsSpec SimplifyEquationClaimsSpec
  SimplifyEnvironmentsMachineSpec SimplifyMeetClaimsCallsSpec.

Theorem gmeet_claims_give_calls : gmeet_claims_give_calls_statement.
Proof.
  intros O El_o O1 El_o1 MC St te_c ty_c Dacc Smp BVar Rs meet H te ty1 ty2
    s0.
  split.
  - intros k s Hok _ Hheld.
    pose proof (g_meet_ok _ _ _ _ _ _ _ _ _ _ H) as Ht.
    generalize (fun tenv t1 t2 => Ht te ty1 ty2 tenv t1 t2 k s Hok Hheld).
    unfold gwp.
    destruct (m_run MC _ (meet te ty1 ty2) k s) as [answer s' | e s' | ];
      [ | intros _; exact I | intros _; exact I].
    intros Hw tenv t1 t2 Hasked ty te' Ha.
    exact (Hw tenv t1 t2 Hasked ty te' Ha).
  - intros k s Hok _ Hheld.
    pose proof (g_meet_bottom _ _ _ _ _ _ _ _ _ _ H) as Ht.
    generalize (fun tenv t1 t2 => Ht te ty1 ty2 tenv t1 t2 k s Hok Hheld).
    unfold gwp.
    destruct (m_run MC _ (meet te ty1 ty2) k s) as [answer s' | e s' | ];
      [ | intros _; exact I | intros _; exact I].
    intros Hw tenv t1 t2 Hasked Ha.
    exact (Hw tenv t1 t2 Hasked Ha).
Qed.

Theorem gmeet_calls_give_claims : gmeet_calls_give_claims_statement.
Proof.
  intros O El_o O1 El_o1 MC St te_c ty_c Dacc Smp BVar Rs meet Hrefl H.
  constructor.
  - intros te ty1 ty2 tenv t1 t2 k s Hok Hheld.
    destruct (H te ty1 ty2 s) as (Hw & _).
    generalize (Hw k s Hok (Hrefl s) Hheld). unfold gwp.
    destruct (m_run MC _ (meet te ty1 ty2) k s) as [answer s' | e s' | ];
      [ | intros _; exact I | intros _; exact I].
    intros W Hasked ty te' Ha. exact (W tenv t1 t2 Hasked ty te' Ha).
  - intros te ty1 ty2 tenv t1 t2 k s Hok Hheld.
    destruct (H te ty1 ty2 s) as (_ & Hb).
    generalize (Hb k s Hok (Hrefl s) Hheld). unfold gwp.
    destruct (m_run MC _ (meet te ty1 ty2) k s) as [answer s' | e s' | ];
      [ | intros _; exact I | intros _; exact I].
    intros W Hasked Ha. exact (W tenv t1 t2 Hasked Ha).
Qed.

Print Assumptions gmeet_claims_give_calls.
Print Assumptions gmeet_calls_give_claims.
