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


(* THE PROOFS OF THE STATEMENTS OF SimplifyTermsCallsSpec.v: the claim
   of an equation with three parts gives the claim with two; at an
   anchor, the claim with two parts and the premise on the call give
   what the field of three parts says of the call; the sentence at
   each state with [ok], of each reading, gives the premise at each
   anchor; and the sentence of one reading (the third part of the
   claim of an equation; [gmeet_one_terms] for a meet) gives it where
   two readings of one environment at one state have the same members
   at the normal mode. Each proof opens the forms ([gif_returns_ok],
   [glater_ok], [gwp]) and takes the cases of the run of the call.

   This file follows no file of the compiler. *)

From Stdlib Require Import ZArith Bool List.
From OxCamlFlambda2 Require Import FlambdaModel.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar FlambdaTypingEnv.
From SimplifyPort Require Import Port_monad.
From SimplifyPort.decl Require Or_bottom.
From SimplifyPortAgainstModel Require Import SimplifyMachineSpec
  SimplifyCodesSpec SimplifyMachineReadingsSpec SimplifyEquationClaimsSpec
  SimplifyEnvironmentsMachineSpec SimplifyTermsCallsSpec.

Theorem gequation_claims_give_sound : gequation_claims_give_sound_statement.
Proof.
  intros O El_o O1 El_o1 MC St te_c nm_c ty_c Dacc Smp BVar D Rs tn nr
    add_equation [H]. constructor. intros te nm ty tenv n t k s Hok Hheld.
  generalize (H te nm ty tenv n t k s Hok Hheld). unfold gwp.
  destruct (m_run MC _ (add_equation te nm ty) k s) as [te' s' | e s' | ];
    [ | intros _; exact I | intros _; exact I].
  intros Hw Hasked. destruct (Hw Hasked) as (tenv' & Hr & Hv & _).
  exists tenv'. exact (conj Hr Hv).
Qed.

Theorem gequation_sound_at_call : gequation_sound_at_call_statement.
Proof.
  intros O El_o O1 El_o1 MC St te_c nm_c ty_c Dacc Smp BVar D Rs tn nr
    add_equation [H] te nm ty tenv n t s0 Hcalls k s Hok Hstays Hheld.
  generalize (H te nm ty tenv n t k s Hok Hheld)
    (Hcalls k s Hok Hstays Hheld).
  unfold gwp.
  destruct (m_run MC _ (add_equation te nm ty) k s) as [te' s' | e s' | ];
    [ | intros _ _; exact I | intros _ _; exact I].
  intros Hw Hk Hasked. destruct (Hw Hasked) as (tenv' & Hr & Hv).
  exists tenv'. split; [exact Hr | ]. split; [exact Hv | ].
  destruct Hasked as (He & _ & Ht & Hf & Htf).
  exact (Hk tenv tenv' t He Ht Hf Htf Hr).
Qed.

Theorem gequation_terms_all_give_calls : gequation_terms_all_give_calls_statement.
Proof.
  intros O El_o O1 El_o1 MC St te_c nm_c ty_c Dacc Smp BVar Rs add_equation
    H te nm ty s0 k s Hok _ Hheld.
  exact (H te nm ty k s Hok Hheld).
Qed.

Theorem gmeet_all_give_terms_calls : gmeet_all_give_terms_calls_statement.
Proof.
  intros O El_o O1 El_o1 MC St te_c ty_c Dacc Smp BVar Rs meet H te ty1 ty2
    s0 k s Hok _ Hheld.
  pose proof (ge_meet_terms _ _ _ _ _ _ _ _ _ _ H) as Ht.
  generalize (fun tenv t1 t2 => Ht te ty1 ty2 tenv t1 t2 k s Hok Hheld).
  unfold gwp.
  destruct (m_run MC _ (meet te ty1 ty2) k s) as [answer s' | e s' | ];
    [ | intros _; exact I | intros _; exact I].
  intros Hw tenv t1 t2 Hasked ty te' tenv' t Ha Hr Hty.
  exact (Hw tenv t1 t2 Hasked ty te' tenv' t Ha Hr Hty).
Qed.

Theorem gequation_claims_give_terms_calls : gequation_claims_give_terms_calls_statement.
Proof.
  intros O El_o O1 El_o1 MC St te_c nm_c ty_c Dacc Smp BVar D Rs tn nr
    add_equation [H] Hone te nm ty s0 Hname k s Hok Hstays Hheld.
  destruct (Hname s Hstays) as [n Hn].
  generalize (fun tenv t => H te nm ty tenv n t k s Hok Hheld). unfold gwp.
  destruct (m_run MC _ (add_equation te nm ty) k s) as [te' s' | e s' | ];
    [ | intros _; exact I | intros _; exact I].
  intros Hw tenv tenv' t He Ht Hf Htf Hr x.
  destruct (Hw tenv t (conj He (conj Hn (conj Ht (conj Hf Htf)))))
    as (tenv0 & Hr0 & _ & Hm).
  exact (eq_trans (Hone s' te' tenv0 tenv' Hr0 Hr x) (Hm x)).
Qed.

Theorem gmeet_one_terms_gives_calls : gmeet_one_terms_gives_calls_statement.
Proof.
  intros O El_o O1 El_o1 MC St te_c ty_c Dacc Smp BVar Rs meet Ht Hone te ty1
    ty2 s0 k s Hok _ Hheld.
  generalize (fun tenv t1 t2 => Ht te ty1 ty2 tenv t1 t2 k s Hok Hheld).
  unfold gwp.
  destruct (m_run MC _ (meet te ty1 ty2) k s) as [answer s' | e s' | ];
    [ | intros _; exact I | intros _; exact I].
  intros Hw tenv t1 t2 Hasked ty te' tenv' t Ha Hr Hty x.
  destruct (Hw tenv t1 t2 Hasked ty te' Ha) as (tenv0 & t0 & Hr0 & _ & Hm).
  exact (eq_trans (Hone s' te' tenv0 tenv' Hr0 Hr x) (Hm x)).
Qed.

Print Assumptions gequation_claims_give_sound.
Print Assumptions gequation_sound_at_call.
Print Assumptions gequation_terms_all_give_calls.
Print Assumptions gmeet_all_give_terms_calls.
Print Assumptions gequation_claims_give_terms_calls.
Print Assumptions gmeet_one_terms_gives_calls.
