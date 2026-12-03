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

(* THE PROOFS OF THE STATEMENTS OF
   SimplifyLetContHandlerOneUseSymbolsSpec.v.

   THE ORDER. 1. The statement of the function with the symbols at
   the declared call of a trace ([one_use_symbols_at_trace]): its
   whole premise is the conjunction of its parts, the state of the
   call and what it holds being those of the trace; the contract of
   the text says that the text returned, at that fuel and from that
   state, the reading of what the declared call returned. 2. The
   clause gives the clause of the form with the symbols
   ([let_cont_one_use_symbols_asks_gives]), down the nest; the
   reading of the accumulator of the call on the handler is
   [handler_accumulator_reads] (SimplifyLetContHandlerReadsProofs.v).
   3. The monotony.

   This file follows no file of the compiler. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaValueSpec FlambdaSemanticsSpec FlambdaAlphaSpec FlambdaNominalSpec
  FlambdaBindersSpec FlambdaSubkindSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaBindingTime FlambdaTypingEnv FlambdaTypingEnvSpec
  FlambdaTypingEnvInvariantSpec FlambdaMeetSpec FlambdaMeetKeepsSpec.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.Simplify_expr SimplifyPort.Simplify_let_cont_expr.
From SimplifyPort.decl Require Continuation Downwards_acc Flambda
  Num_occurrences One_continuation_use Or_unknown Simplified_expr
  Simplify_common.
From SimplifyPortAgainstModel Require Import SimplifyJoinUseEnvSpec
  SimplifyJoinHandlerOneUseStatesSpec SimplifyJoinHandlerOneUseMadeWithSpec
  SimplifyJoinHandlerOneUseMadeWithStatesSpec
  SimplifyJoinHandlerOneUseMadeWithStatesProofs SimplifyJoinHandlerTextSpec.
From SimplifyPortAgainstModel Require Import SimplifyExprStateLawsSpec
  SimplifyExprInductionSpec.
From SimplifyPortAgainstModel Require Import SimplifyReadingsSpec
  SimplifyJoinUseEnvTextsSpec SimplifyValueTextsStatesSpec.
From SimplifyPortAgainstModel Require Import SimplifyLetContToBodyTraceSpec
  SimplifyLetContToHandlerTraceSpec SimplifyLetContToEndTraceSpec
  SimplifyLetContClausesSpec SimplifyLetContHandlerOneUseSpec
  SimplifyLetContHandlerEnvCallsSpec SimplifyLetContHandlerStatesSpec
  SimplifyLetContHandlerReadsSpec SimplifyLetContHandlerReadsProofs
  SimplifyLetContSymbolsClausesSpec SimplifyLetContHandlerOneUseSymbolsSpec.
From SimplifyPortAgainstModel Require Import SimplifyCodesSpec
  SimplifyCodesDecl SimplifyStatesSpec SimplifyStatesProofs
  SimplifyReachedSpec SimplifyReachedProofs SimplifyDeclCallsSpec
  SimplifyTextCallsSpec SimplifyListTactics SimplifyHeldLawsSpec
  SimplifyHeldLawsProofs.
Import ListNotations.

(* ======================================================================== *)
(* 1. The statement with the symbols at the declared call of a trace        *)
(* ======================================================================== *)

Theorem one_use_symbols_at_trace : one_use_symbols_at_trace_statement.
Proof.
  intros starts Rs X Xs J Dv Dn tv vr tnm nmr Vs good tr o ht use tenv_use
    args symbols St Htexts [Hclaims Hfollows] Hgood Hsym Hht Hhe Hasks.
  pose proof (reached_stays_laws list_of_record (simplify_start starts)
                (simplify_seed starts)) as L.
  destruct Hht as (_ & _ & _ & _ & Hend).
  unfold end_holds in Hend. cbv zeta in Hend.
  destruct Hend as (Rjoin & _).
  destruct Hhe as (_ & _ & _ & Hok18 & Hheld18).
  destruct Hasks as (Euse & Hprem & Hinl & Hextra & Hcalls).
  (* The whole premise of the statement, at the state of the call of
     the join. *)
  held_split L.
  assert
    (Hheld :
       held St (hp_u18 (ht_prep ht))
         (hp_env_at_fork (ht_prep ht),
          hh_consts (hm_head (hp_mid (ht_prep ht))),
          hp_lifted_epa (ht_prep ht)))
    by held_solve L.
  assert
    (Hwhole :
       port_handler_one_use_symbols_premise St Rs X Xs J tv vr tnm nmr Vs
         None (th_params (bt_head tr)) use (hp_env_at_fork (ht_prep ht))
         (hh_consts (hm_head (hp_mid (ht_prep ht))))
         (hp_lifted_epa (ht_prep ht)) tenv_use args (lo_params o)
         (lo_kinds o) symbols (hp_u18 (ht_prep ht)))
    by exact
         (conj Hprem
            (conj Hclaims
               (conj Hfollows
                  (conj Hheld (conj Hinl (conj Hextra Hcalls)))))).
  (* The statement, of the text; and the text returned what the
     declared call returned, read as the record of the text. *)
  pose proof
    (handler_one_use_made_with_symbols starts Rs X Xs J Dv Dn tv vr tnm nmr
       Vs good Hgood symbols Hsym None None use
       (hp_env_at_fork (ht_prep ht))
       (hh_consts (hm_head (hp_mid (ht_prep ht)))) (th_params (bt_head tr))
       (hp_lifted_epa (ht_prep ht)) tenv_use args (lo_params o) (lo_kinds o)
       (hh_n (hm_head (hp_mid (ht_prep ht)))) (hp_u18 (ht_prep ht)) Hwhole)
    as Hwp.
  pose proof
    (text_compute_handler_env Htexts None None [use] false
       (hp_env_at_fork (ht_prep ht))
       (hh_consts (hm_head (hp_mid (ht_prep ht)))) (th_params (bt_head tr))
       (hp_lifted_epa (ht_prep ht))
       (hh_n (hm_head (hp_mid (ht_prep ht)))) (hp_u18 (ht_prep ht)))
    as Et.
  unfold join_computation in Rjoin. rewrite Euse in Rjoin.
  rewrite run_bind, Rjoin, run_ret in Et.
  unfold wp, ends in Hwp. rewrite <- Et in Hwp.
  destruct Hwp as (_ & _ & target & Hreads & Hmade).
  exists target. split; [exact Hreads | exact Hmade].
Qed.

(* ======================================================================== *)
(* 2. The clause gives the clause of the form with the symbols              *)
(* ======================================================================== *)

Theorem let_cont_one_use_symbols_asks_gives : let_cont_one_use_symbols_asks_gives_statement.
Proof.
  intros starts Rs X Xs J Dv Dn tv vr tnm nmr Vs Ss Wks Us Ws good covered
    uses_of kept reads A St Htexts Hgroups Hgood L TF TH Hdenv Hdacc Hvt
    Kflow Kfold Hclaims s dacc tenv metadata_of expr k_m h_m body_m
    [Hnouse Hnest].
  split; [exact Hnouse | ].
  intros n0 s0 Hok0 Hst0 Hx0. specialize (Hnest n0 s0 Hok0 Hst0 Hx0).
  unfold wp, ends in Hnest |- *.
  destruct (run (SimplifyPort.decl.Flambda.Expr.descr expr) n0 s0)
    as [d s1 | e s1 | ]; [ | exact I | exact I].
  intros handler occ traps cbl dtu n Ed.
  destruct (Hnest handler occ traps cbl dtu n Ed) as [Hrec Htr].
  split; [exact Hrec | ].
  intros tr E1 E2 E3 Hth Hte.
  destruct (Htr tr E1 E2 E3 Hth Hte) as (Hc1 & Hc2 & o & Hb & Hab).
  split; [exact Hc1 | split; [exact Hc2 | ]].
  exists o. split; [exact Hb | ].
  intros s0' dacc0 se0 Hok Hst Hpost.
  destruct (Hab s0' dacc0 se0 Hok Hst Hpost) as (c1 & c2 & c3 & c4 & Hh).
  split; [exact c1 | split; [exact c2 | split; [exact c3 | ]]].
  split; [exact c4 | ].
  intros ht Hf Hht Hhe.
  destruct (Hh ht Hf Hht Hhe)
    as (use & tenv_use & args & symbols & metadata_h & Hou & Hsym & Hus
        & Hfresh & Hmd & Hrest).
  (* THE ENVIRONMENT THAT THE JOIN ANSWERED HAS [use_made_with], by the
     statement of the function with the symbols. *)
  destruct
    (one_use_symbols_at_trace starts Rs X Xs J Dv Dn tv vr tnm nmr Vs good tr
       o ht use tenv_use args symbols Htexts Hgroups Hgood Hsym Hht Hhe Hou)
    as (target & Hreads & Hmade).
  destruct (Hrest target Hreads Hmade) as (r1 & r3 & rA & r5).
  (* THE ACCUMULATOR OF THE CALL ON THE HANDLER READS AS [target]. *)
  pose proof
    (handler_accumulator_reads starts Rs Xs Us Ws _ tr ht L TF TH Hdenv Hdacc
       Hvt Kflow Kfold Hclaims Hte Hht target Hreads)
    as r2.
  exists tenv_use, args, symbols, target, metadata_h.
  split; [exact Hus | split; [exact Hfresh | split; [exact Hmade | ]]].
  split; [exact r1 | split; [exact r2 | ]].
  split; [exact (proj1 (proj1 Hmade)) | ].
  split; [exact r3 | split; [exact rA | split; [exact Hmd | exact r5]]].
Qed.

(* ======================================================================== *)
(* 3. The clause is monotone                                                *)
(* ======================================================================== *)

Theorem let_cont_one_use_symbols_asks_monotone : let_cont_one_use_symbols_asks_monotone_statement.
Proof.
  intros St Rs X Xs J Dv Dn tv vr tnm nmr Vs Ss Wks good covered uses_of kept
    reads A A' HA s dacc tenv metadata_of expr k_m h_m body_m [Hnouse Hnest].
  split; [exact Hnouse | ].
  intros n0 s0 Hok0 Hst0 Hx0. specialize (Hnest n0 s0 Hok0 Hst0 Hx0).
  unfold wp, ends in Hnest |- *.
  destruct (run (SimplifyPort.decl.Flambda.Expr.descr expr) n0 s0)
    as [d s1 | e s1 | ]; [ | exact I | exact I].
  intros handler occ traps cbl dtu n Ed.
  destruct (Hnest handler occ traps cbl dtu n Ed) as [Hrec Htr].
  split; [exact Hrec | ].
  intros tr E1 E2 E3 Hth Hte.
  destruct (Htr tr E1 E2 E3 Hth Hte) as (Hc1 & Hc2 & o & Hb & Hab).
  split; [exact Hc1 | split; [exact Hc2 | ]].
  exists o. split.
  - destruct Hb
      as (b1 & b2 & b3 & b4 & b5 & b6 & b7 & b8 & b9 & b10 & b11 & b12 & b13
          & bA & b15 & b16).
    exact
      (conj b1 (conj b2 (conj b3 (conj b4 (conj b5 (conj b6 (conj b7
         (conj b8 (conj b9 (conj b10 (conj b11 (conj b12 (conj b13
           (conj (HA _ _ _ _ _ _ bA) (conj b15 b16))))))))))))))).
  - intros s0' dacc0 se0 Hok Hst Hpost.
    destruct (Hab s0' dacc0 se0 Hok Hst Hpost) as (c1 & c2 & c3 & c4 & Hh).
    split; [exact c1 | split; [exact c2 | split; [exact c3 | ]]].
    split; [exact c4 | ].
    intros ht Hf Hht Hhe.
    destruct (Hh ht Hf Hht Hhe)
      as (use & tenv_use & args & symbols & metadata_h & h1 & h2 & h3 & h4
          & h5 & Hrest).
    exists use, tenv_use, args, symbols, metadata_h.
    split; [exact h1 | split; [exact h2 | split; [exact h3 | ]]].
    split; [exact h4 | split; [exact h5 | ]].
    intros target Hreads Hmade.
    destruct (Hrest target Hreads Hmade) as (r1 & r3 & rA & r5).
    exact (conj r1 (conj r3 (conj (HA _ _ _ _ _ _ rA) r5))).
Qed.
