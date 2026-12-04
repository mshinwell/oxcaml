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

(* CR mshinwell: ONE STEP OF THE PROOF BELOW (a [destruct]) WRITES OUT
   ONE CALL OF Simplify_let_cont_expr.v at the values of a trace: the
   declared [Flow.Acc.enter_continuation] given the four arguments
   that [simplify_handler] gives it where it enters the continuation
   (its lines 2067 to 2070), run on the flow accumulator of the text
   of the accumulator. That file follows
   middle_end/flambda2/simplify/simplify_let_cont_expr.ml (Git blob
   1e6776fc47b1065bac6f7441cda8d138509731a2), a file under the
   compiler's licence (LGPL-2.1 with the special exception on linking,
   the file LICENSE at the root of this repository). The head above
   is the MIT head of this folder. Which notice should this file
   carry: the donor's head, this one, or both with separately scoped
   notices? *)

(* THE PROOF OF THE STATEMENT OF SimplifyLetContHandlerReadsSpec.v
   ([handler_accumulator_reads]). The states between the join and
   the call on the handler ([handler_trace_states],
   SimplifyLetContHandlerStatesProofs.v). The reading of the typing
   environment of the text of the environment that the join answered
   is carried to the state of the first call (the text follows the
   states; the reading of a typing environment held follows them);
   through the two calls on the environment ([de_with_code_age_reads],
   [de_bump_scope_reads], SimplifyLetContHandlerEnvCallsProofs.v,
   with the two claims at the calls of the trace); and to the state
   of the call on the handler. The three calls on the accumulator,
   each as its text read at that state, keep the environment that
   [DA.with_denv] put there. The landed
   [text_env_gives_accumulator] (SimplifyValueTextsStatesProofs.v)
   then gives the reading of the accumulator.

   This file follows no file of the compiler beside what the CR
   above says. *)

From Stdlib Require Import ZArith List.
From OxCamlFlambda2Types Require Import FlambdaTypingEnv.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.env.Downwards_acc SimplifyPort.env.Downwards_env.
From SimplifyPort.decl Require Bound_parameters Continuation
  Continuation_uses_env Downwards_acc Downwards_env Flambda2_types Flow
  Join_points.
From SimplifyPortAgainstModel Require Import SimplifyReadingsSpec
  SimplifyExprContractsSpec SimplifyExprReadingsSpec SimplifyBindingSpec
  SimplifyExprStateLawsSpec SimplifyJoinUseEnvTextsSpec
  SimplifyJoinUseEnvTextsProofs SimplifyValueTextsStatesSpec
  SimplifyValueTextsStatesProofs.
From SimplifyPortAgainstModel Require Import
  SimplifyLetContToBodyTraceSpec SimplifyLetContToHandlerTraceSpec
  SimplifyLetContHandlerEnvCallsSpec SimplifyLetContHandlerEnvCallsProofs
  SimplifyLetContHandlerStatesSpec SimplifyLetContHandlerStatesProofs
  SimplifyLetContHandlerReadsSpec.
From SimplifyPortAgainstModel Require Import SimplifyCodesSpec
  SimplifyCodesDecl SimplifyStatesSpec SimplifyReachedSpec
  SimplifyTextCallsSpec.
Import ListNotations.

Theorem handler_accumulator_reads : handler_accumulator_reads_statement.
Proof.
  intros starts Rs Xs Us Ws c tr ht St L TF TH Hdenv Hdacc Hvt Kflow Kfold
    Hclaims Hend Hht target Hread.
  destruct (handler_trace_states starts c tr ht Hend Kflow Kfold Hht)
    as (Hok19 & Hh19 & Hst1921 & Hok21 & Hh21 & Hok22 & Hh22 & Hok23 & Hh23
        & Hst2334).
  destruct (Hclaims tr ht Hht) as [Hc1 Hc2]. cbv zeta in Hc1, Hc2.
  pose proof Hht as (_ & _ & _ & _ & Heh).
  unfold end_holds in Heh. cbv zeta in Heh.
  destruct Heh
    as (_ & _ & _ & _ & R22 & R23 & _ & _ & _ & R27 & _ & _ & _ & _ & R32
        & _ & R34).
  (* From the state after the join to the call on the relation. *)
  assert
    (E21 :
      port_de_te Xs (ht_u21 ht) (JPd.handler_env (ht_join ht))
      = port_de_te Xs (ht_u19 ht) (JPd.handler_env (ht_join ht))).
  { unfold port_de_te, denv_typing_env.
    rewrite (de_text_follows _ _ _ _ L (ht_u19 ht) (ht_u21 ht) _ Hst1921
               Hh19).
    reflexivity. }
  assert
    (Hread21 :
      env_reads (Rs (ht_u21 ht))
        (port_de_te Xs (ht_u21 ht) (JPd.handler_env (ht_join ht))) target).
  { rewrite E21.
    exact
      (proj2
         (te_env_follows _ _ TF (ht_u19 ht) (ht_u21 ht) _ target Hst1921
            (TH (ht_u19 ht) _ Hok19 Hh19))
         Hread). }
  (* The two calls on the environment. *)
  pose proof
    (de_with_code_age_reads starts Rs Xs Us Ws L Hdenv (ht_car ht)
       (JPd.handler_env (ht_join ht)) (ht_henv0 ht) _ (ht_u21 ht) (ht_u22 ht)
       Hok21 Hh21 R22 Hc1 target Hread21)
    as Hread22.
  pose proof
    (de_bump_scope_reads starts Rs Xs Us Ws L Hdenv (ht_henv0 ht)
       (ht_henv ht) _ (ht_u22 ht) (ht_u23 ht) Hok22 Hh22 R23 Hc2 target
       Hread22)
    as Hread23.
  (* To the state of the call on the handler. *)
  assert
    (E34 :
      port_de_te Xs (ht_u34 ht) (ht_henv ht)
      = port_de_te Xs (ht_u23 ht) (ht_henv ht)).
  { unfold port_de_te, denv_typing_env.
    rewrite (de_text_follows _ _ _ _ L (ht_u23 ht) (ht_u34 ht) _ Hst2334
               Hh23).
    reflexivity. }
  assert
    (Hread34 :
      env_reads (Rs (ht_u34 ht)) (port_de_te Xs (ht_u34 ht) (ht_henv ht))
        target).
  { rewrite E34.
    exact
      (proj2
         (te_env_follows _ _ TF (ht_u23 ht) (ht_u34 ht) _ target Hst2334
            (TH (ht_u23 ht) _ Hok23 Hh23))
         Hread23). }
  (* The three calls on the accumulator, each as its text, read at the
     state of the call on the handler. *)
  pose proof
    (text_of_returned _ _ _ _ _ _ _
       (text_da_with_denv_at Xs Hdacc (ht_u34 ht) _ _ _ _) R27)
    as T27.
  unfold DAt.with_denv in T27. rewrite run_ret in T27.
  injection T27 as T27 _.
  pose proof
    (text_of_returned _ _ _ _ _ _ _
       (text_da_with_continuation_uses_env Xs Hdacc (ht_u34 ht) _ _ _ _)
       R32)
    as T32.
  unfold DAt.with_continuation_uses_env in T32. rewrite run_ret in T32.
  injection T32 as T32 _.
  pose proof
    (text_of_returned _ _ _ _ _ _ _
       (text_da_enter_flow Xs Hdacc (ht_u34 ht) _ _ _ _ _ _ _) R34)
    as T34.
  unfold DAt.map_flow_acc in T34. rewrite run_bind in T34.
  destruct
    (run
       (FAd.enter_continuation (th_cont (bt_head tr)) false false
          (ht_all_params ht)
          (DAt.flow_acc (da_text (Xs (ht_u34 ht)) (ht_dacc5 ht))))
       (hh_n (hm_head (hp_mid (ht_prep ht)))) (ht_u33 ht))
    as [fa s1 | e s1 | ]; [ | discriminate T34 | discriminate T34 ].
  rewrite run_ret in T34. injection T34 as T34 _.
  apply (text_env_gives_accumulator (Rs (ht_u34 ht)) (Xs (ht_u34 ht))
           (Hvt (ht_u34 ht)) (ht_dacc_h ht) target).
  unfold accumulator_typing_env.
  rewrite <- T34. cbn [DAt.update_flow_acc DAt.denv].
  rewrite <- T32. cbn [DAt.update_continuation_uses_env DAt.denv].
  rewrite <- T27. cbn [DAt.update_denv DAt.denv].
  exact Hread34.
Qed.
