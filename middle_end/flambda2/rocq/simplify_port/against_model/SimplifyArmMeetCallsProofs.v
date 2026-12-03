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


(* THE PROOF OF THE STATEMENT OF SimplifyArmMeetCallsSpec.v: the claims
   of each reading ([gmeet_every_claims]), by the field
   [ge_meet_kept], give the premise on a call at each [s0]. The proof
   opens the forms ([glater_ok], [gwp]) and takes the cases of the run
   of the call. It repeats the proof of [gmeet_all_give_terms_calls]
   (SimplifyTermsCallsProofs.v) at the field [ge_meet_kept].

   No function of the compiler is transcribed in this file. *)

From Stdlib Require Import ZArith Bool List.
From OxCamlFlambda2 Require Import FlambdaModel.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar FlambdaTypingEnv.
From SimplifyPort Require Import Port_monad.
From SimplifyPort.decl Require Or_bottom.
From SimplifyPortAgainstModel Require Import SimplifyMachineSpec
  SimplifyCodesSpec SimplifyMachineReadingsSpec SimplifyEquationClaimsSpec
  SimplifyEnvironmentsMachineSpec SimplifyArmMeetCallsSpec.

Theorem gmeet_all_give_kept_calls : gmeet_all_give_kept_calls_statement.
Proof.
  intros O El_o O1 El_o1 MC St te_c ty_c Dacc Smp BVar Rs meet H te ty1 ty2
    s0 k s Hok _ Hheld.
  pose proof (ge_meet_kept _ _ _ _ _ _ _ _ _ _ H) as Ht.
  generalize (fun tenv t1 t2 => Ht te ty1 ty2 tenv t1 t2 k s Hok Hheld).
  unfold gwp.
  destruct (m_run MC _ (meet te ty1 ty2) k s) as [answer s' | e s' | ];
    [ | intros _; exact I | intros _; exact I].
  intros Hw tenv t1 t2 Hasked ty te' tenv' t Ha Hr Hty.
  exact (Hw tenv t1 t2 Hasked ty te' tenv' t Ha Hr Hty).
Qed.

Print Assumptions gmeet_all_give_kept_calls.
