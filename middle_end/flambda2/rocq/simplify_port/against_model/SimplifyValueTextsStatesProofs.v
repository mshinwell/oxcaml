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


(* THE PROOFS OF THE STATEMENTS OF SimplifyValueTextsStatesSpec.v: the
   instance over a machine is the group at the reading of every state
   (by the statement of SimplifyRunsAsTextProofs.v that a call runs as
   a value over the machine of the text exactly where it runs as the
   return of the value); the landed group gives the two claims; and
   the two statements on the reading of an accumulator, by the proofs
   of the landed lemmas [accumulator_text_env] and
   [text_env_accumulator] with the two fields that they name. NOTHING
   HERE IS PROVED OF THE COMPILER.

   This file follows no file of the compiler. *)

From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.env.Downwards_acc SimplifyPort.env.Downwards_env.
From SimplifyPort.decl Require Downwards_acc Downwards_env Flambda2_types.
From OxCamlFlambda2Types Require Import FlambdaTypingEnv.
From SimplifyPortAgainstModel Require Import
  FlambdaPortIntArithInvalidProofs SimplifyTactics SimplifyApplyContProofs
  SimplifyBindingSpec SimplifyMachineSpec SimplifyRunsAsTextSpec
  SimplifyRunsAsTextProofs SimplifyValueTextsMachineSpec
  SimplifyValueTextsStatesSpec.

Theorem port_value_text_claims_iff : port_value_text_claims_iff_statement.
Proof.
  intro Xs. unfold port_value_text_claims. split.
  - intros [H1 H2] s. constructor.
    + intro dacc. apply (proj2 (port_runs_as_value _ _ _)).
      exact (H1 s dacc).
    + intro denv. apply (proj2 (port_runs_as_value _ _ _)).
      exact (H2 s denv).
  - intro H. constructor.
    + intros sx dacc. apply (proj1 (port_runs_as_value _ _ _)).
      exact (reify_text_da_denv _ (H sx) dacc).
    + intros sx denv. apply (proj1 (port_runs_as_value _ _ _)).
      exact (reify_text_de_typing_env _ (H sx) denv).
Qed.

Theorem texts_give_value_text_claims : texts_give_value_text_claims_statement.
Proof.
  intros X HT. constructor.
  - exact (text_da_denv X HT).
  - exact (text_de_typing_env X HT).
Qed.

Theorem accumulator_gives_text_env : accumulator_gives_text_env_statement.
Proof.
  intros R X HT dacc tenv s Hacc. unfold accumulator_typing_env.
  destruct (rat_ret_returns _ _ _ 0 s (reify_text_da_denv X HT dacc))
    as (denv & Hrun & Hd).
  cbv beta in Hd. subst denv.
  specialize (Hacc 0 s). unfold wp, ends in Hacc. rewrite Hrun in Hacc.
  destruct
    (rat_ret_returns _ _ _ 0 s
       (reify_text_de_typing_env X HT
          (SimplifyPort.env.Downwards_acc.denv (da_text X dacc))))
    as (te & Hrun' & Hte).
  cbv beta in Hte. subst te.
  specialize (Hacc 0 s). unfold wp, ends in Hacc. rewrite Hrun' in Hacc.
  exact Hacc.
Qed.

Theorem text_env_gives_accumulator : text_env_gives_accumulator_statement.
Proof.
  intros R X HT dacc tenv Henv. unfold accumulator_reads.
  eapply if_returns_weaken;
    [exact (rat_ret _ _ _ (reify_text_da_denv X HT dacc)) | ].
  intros denv Hdenv. cbv beta in Hdenv. subst denv.
  eapply if_returns_weaken;
    [exact (rat_ret _ _ _ (reify_text_de_typing_env X HT _)) | ].
  intros te Hte. cbv beta in Hte. subst te. exact Henv.
Qed.
