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

(* CR mshinwell: EACH OF THE TWO PROOFS BELOW HAS ONE STEP (a
   [destruct]) THAT WRITES OUT ONE CALL OF env/Downwards_env.v at the
   values of a state: the call on the typing environment that the
   text of [with_code_age_relation] makes (its lines 1891 to 1896)
   and the one that the text of [bump_current_level_scope] makes (its
   lines 754 to 757). That file follows
   middle_end/flambda2/simplify/env/downwards_env.ml (Git blob
   fe73117d4c5332850e055ad644d58f98927424f7), a file under the
   compiler's licence (LGPL-2.1 with the special exception on linking,
   the file LICENSE at the root of this repository). The head above
   is the MIT head of this folder. Which notice should this file
   carry: the donor's head, this one, or both with separately scoped
   notices? *)

(* THE PROOFS OF THE TWO STATEMENTS OF
   SimplifyLetContHandlerEnvCallsSpec.v. Each by the steps of
   [with_replay_text_gives] (SimplifyJoinUseEnvTextsProofs.v): the
   declared call keeps ([k_with_car], [k_bump] of
   SimplifyLetContToHandlerTraceProofs.v), so the state after comes
   after and the text of the environment given is the same there
   ([de_text_follows]); the claim of text, read at the state after,
   says that the text returned the text of the environment answered;
   the text is one call on the typing environment, then the record
   with its answer; the claim at that call.

   This file follows no file of the compiler beside what the CR
   above says. *)

From Stdlib Require Import ZArith List.
From OxCamlFlambda2Types Require Import FlambdaTypingEnv.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.env.Downwards_env.
From SimplifyPort.decl Require Downwards_env Flambda2_types.
From SimplifyPortAgainstModel Require Import SimplifyReadingsSpec
  SimplifyExprContractsSpec SimplifyExprReadingsSpec
  SimplifyExprStateLawsSpec SimplifyJoinUseEnvTextsSpec
  SimplifyJoinUseEnvTextsProofs SimplifyLetContToHandlerTraceProofs
  SimplifyLetContHandlerEnvCallsSpec.
From SimplifyPortAgainstModel Require Import SimplifyCodesSpec
  SimplifyCodesDecl SimplifyStatesSpec SimplifyReachedSpec
  SimplifyTextCallsSpec.
Import ListNotations.

Theorem de_with_code_age_reads : de_with_code_age_reads_statement.
Proof.
  intros starts Rs Xs Us Ws St L Htexts car denv denv' n s s' Hok Hheld Hm
    Hclaim tenv Hreads.
  pose proof
    (wp_returned _ _ _ _ _ _ _ (k_with_car starts car denv n s Hok Hheld) Hm)
    as Hq.
  destruct Hq as (_ & _ & _ & Hstays).
  assert (Hd : held St s denv) by exact (proj2 Hheld).
  pose proof (de_text_follows _ _ _ _ L s s' denv Hstays Hd) as Hfollow.
  cbv beta in Hfollow.
  pose proof
    (text_of_returned _ _ _ _ _ _ _
       (text_de_with_code_age_relation Xs Htexts s' car denv n s) Hm)
    as Ht.
  unfold DEt.with_code_age_relation in Ht. rewrite run_bind in Ht.
  rewrite Hfollow in Ht.
  destruct
    (run
       (TEd.with_code_age_relation
          (DEt.typing_env (de_text (Xs s) denv)) car)
       n s)
    as [te1 s1 | e s1 | ] eqn:Hte; [ | discriminate Ht | discriminate Ht ].
  rewrite run_ret in Ht. injection Ht as Ht Hs. subst s1.
  assert (E : port_de_te Xs s' denv' = te1).
  { unfold port_de_te, denv_typing_env. rewrite <- Ht. reflexivity. }
  rewrite E.
  exact (Hclaim te1 s' Hte tenv Hreads).
Qed.

Theorem de_bump_scope_reads : de_bump_scope_reads_statement.
Proof.
  intros starts Rs Xs Us Ws St L Htexts denv denv' n s s' Hok Hheld Hm Hclaim
    tenv Hreads.
  pose proof
    (wp_returned _ _ _ _ _ _ _ (k_bump starts denv n s Hok Hheld) Hm) as Hq.
  destruct Hq as (_ & _ & _ & Hstays).
  pose proof (de_text_follows _ _ _ _ L s s' denv Hstays Hheld) as Hfollow.
  cbv beta in Hfollow.
  pose proof
    (text_of_returned _ _ _ _ _ _ _
       (text_de_bump_current_level_scope Xs Htexts s' denv n s) Hm)
    as Ht.
  unfold DEt.bump_current_level_scope in Ht. rewrite run_bind in Ht.
  rewrite Hfollow in Ht.
  destruct
    (run
       (TEd.bump_current_level_scope (DEt.typing_env (de_text (Xs s) denv)))
       n s)
    as [te1 s1 | e s1 | ] eqn:Hte; [ | discriminate Ht | discriminate Ht ].
  rewrite run_ret in Ht. injection Ht as Ht Hs. subst s1.
  assert (E : port_de_te Xs s' denv' = te1).
  { unfold port_de_te, denv_typing_env. rewrite <- Ht. reflexivity. }
  rewrite E.
  exact (Hclaim te1 s' Hte tenv Hreads).
Qed.
