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


(* A DRAFT, ON THE KIT OF CODES. THE FORM BEFORE GIVES THE GROUP, for
   the claims of a meet, for the two claims of a meet that are a
   group apart, and for the claims of the unknown type of a subkind
   ([gmeet_every_gives_one_statement],
   [gmeet_every_gives_kept_statement],
   [gsubkind_every_gives_one_statement],
   SimplifyEnvironmentsMachineSpec.v): the reading that the form
   before says to exist is the witness, and what the form before says
   of every reading it says of that one. No converse is proved. THE
   FIELD [ge_meet_terms] OF THE FORM BEFORE (the simples at the
   normal name mode) IS NOT USED: the group says nothing of them.

   This file follows no file of the compiler. *)

From Stdlib Require Import ZArith Bool List.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar FlambdaTypingEnv.
From SimplifyPort Require Import Port_monad.
From SimplifyPort.decl Require Or_bottom.
From SimplifyPortAgainstModel Require Import SimplifyMachineSpec
  SimplifyCodesSpec SimplifyMachineReadingsSpec
  SimplifyEnvironmentsMachineSpec.

Theorem gmeet_every_gives_one : gmeet_every_gives_one_statement.
Proof.
  intros O El_o O1 El_o1 MC St te_c ty_c Dacc Smp BVar Rs meet
    [Hreads Hok Hbottom Hterms Halias Hkept].
  constructor.
  - intros te ty1 ty2 tenv t1 t2 n s Hs Hheld.
    specialize (Hreads te ty1 ty2 tenv t1 t2 n s Hs Hheld).
    specialize (Hok te ty1 ty2 tenv t1 t2 n s Hs Hheld).
    unfold gwp in *.
    destruct (m_run MC _ (meet te ty1 ty2) n s) as [answer s' | e s' | ];
      [ | exact I | exact I].
    intros Hasked ty te' Hanswer.
    destruct (Hreads Hasked ty te' Hanswer) as [[t Ht] [tenv' Htenv']].
    exists tenv', t.
    split; [exact Htenv' | ].
    split; [exact Ht | ].
    exact (Hok Hasked ty te' tenv' t Hanswer Htenv' Ht).
  - exact Hbottom.
Qed.

Theorem gmeet_every_gives_kept : gmeet_every_gives_kept_statement.
Proof.
  intros O El_o O1 El_o1 MC St te_c ty_c Dacc Smp BVar Rs meet
    [Hreads Hok Hbottom Hterms Halias Hkept].
  constructor.
  - exact Halias.
  - intros te ty1 ty2 tenv t1 t2 n s Hs Hheld.
    specialize (Hreads te ty1 ty2 tenv t1 t2 n s Hs Hheld).
    specialize (Hkept te ty1 ty2 tenv t1 t2 n s Hs Hheld).
    unfold gwp in *.
    destruct (m_run MC _ (meet te ty1 ty2) n s) as [answer s' | e s' | ];
      [ | exact I | exact I].
    intros Hasked ty te' Hanswer.
    destruct (Hreads Hasked ty te' Hanswer) as [[t Ht] [tenv' Htenv']].
    exists tenv', t.
    split; [exact Htenv' | ].
    split; [exact Ht | ].
    exact (Hkept Hasked ty te' tenv' t Hanswer Htenv' Ht).
Qed.

Theorem gsubkind_every_gives_one : gsubkind_every_gives_one_statement.
Proof.
  intros O El_o O1 El_o1 MC St am_c mw_c ks_c Dacc Te Ty Smp BVar Rs
    subkind_of mw64 unknown_with_subkind [Hreads Hok].
  constructor.
  intros alloc_mode ks k sk Hks n s Hs Hheld.
  specialize (Hreads alloc_mode ks k sk Hks n s Hs Hheld).
  specialize (Hok alloc_mode ks k sk Hks n s Hs Hheld).
  unfold gwp in *.
  destruct (m_run MC _ (unknown_with_subkind alloc_mode mw64 ks) n s)
    as [ty s' | e s' | ]; [ | exact I | exact I].
  destruct Hreads as [t Ht].
  exists t. split; [exact Ht | exact (Hok t Ht)].
Qed.
