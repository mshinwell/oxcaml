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

(* The proof of FlambdaAlphaExitsSpec.v, by the simulation of the model's
   comparison (FlambdaCompareProofs.v: state_matches, matched_step): the
   two runs go in step, and their last states, matched, have matching
   static environments; alpha_equivalent_accepted
   (FlambdaCompareAlphaProofs.v) gives the comparison of the two terms. *)

From Stdlib Require Import ZArith List.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaValueSpec
  FlambdaSemanticsSpec FlambdaSemanticsLawsProofs FlambdaExitWorldSpec
  FlambdaAlphaSpec FlambdaCompareSpec FlambdaCompareProofs
  FlambdaCompareAlphaSpec FlambdaCompareAlphaProofs FlambdaAlphaExitsSpec.
Import ListNotations.

(* The public relation of the Spec is the comparison's [statics_match]. *)
Lemma statics_match_iff (statics statics' : static_env) :
  statics_match statics statics'
  <-> statics_code_match statics statics'
      /\ static_values statics = static_values statics'.
Proof. reflexivity. Qed.

(* Matched states: matched static environments. *)
Lemma matches_statics (s s' : state) :
  state_matches s s' -> statics_match (state_statics s) (state_statics s').
Proof. intros H; destruct H; exact H2. Qed.

Theorem exits_world_match : exits_world_match_statement.
Proof.
  intros e e' vars conts statics hp rd w Halpha [n [last [Hrun [Hstep Hst]]]].
  pose proof (alpha_equivalent_accepted e e' Halpha) as Heq.
  assert (Hm : state_matches (State e vars conts statics hp rd)
                 (State e' vars conts statics hp rd)).
  { apply (State_matches [] []);
      [ exact Heq | apply envs_match_same | apply conts_match_same
      | apply statics_match_same ]. }
  pose proof (bisimulation_run state_matches matched_step n _ _ Hm) as Hr.
  rewrite Hrun in Hr.
  destruct (run n (State e' vars conts statics hp rd)) as [last' | | ]
    eqn:Hrun'; try contradiction.
  pose proof (matched_step last last' Hr) as Hs.
  rewrite Hstep in Hs.
  destruct (step last') as [ | k vs hp' rd' | ] eqn:Hstep'; try contradiction.
  destruct Hs as [Hk [Hvs [Hhp Hrd]]].
  exists (Exit_world k vs (state_statics last') hp' rd'). split.
  - exists n, last'. split; [exact Hrun' |]. split; [| reflexivity].
    rewrite Hstep'. reflexivity.
  - destruct (matches_statics last last' Hr) as [Hcode Hvalues].
    rewrite Hst in Hcode, Hvalues.
    repeat split; cbn; auto.
Qed.
