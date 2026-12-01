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

(* THE PROOFS OF THE STATEMENTS OF SimplifyLetContKeptNoJoinSpec.v.

   THE ORDER. 1. The landed statement at the declared call of a trace
   ([kept_no_join_at_trace]): the whole premise of
   [handler_no_join_machine] is made of its parts
   ([port_handler_no_join_premise_parts]), the state of the call and
   what it holds being those of the trace; the contract of the text
   says that the text returned, at that fuel and from that state,
   the reading of what the declared call returned. 2. The clause
   with no join gives the clause with the environment of the handler
   said ([let_cont_kept_no_join_asks_gives]), down the nest as the
   proof of the monotony goes; then the clause of the kept form
   ([let_cont_kept_no_join_asks_gives_kept], by
   [let_cont_kept_join_asks_gives]). 3. The monotony.

   This file follows no file of the compiler. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaValueSpec FlambdaSemanticsSpec FlambdaAlphaSpec FlambdaNominalSpec
  FlambdaBindersSpec FlambdaSubkindSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaBindingTime FlambdaTypingEnv FlambdaTypingEnvSpec
  FlambdaTypingEnvInvariantSpec FlambdaMeetSpec FlambdaMeetKeepsSpec
  FlambdaJoinEnv FlambdaJoinSpec FlambdaJoinInTermsSpec.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.Simplify_expr SimplifyPort.Simplify_let_cont_expr.
From SimplifyPort.decl Require Apply_cont_rewrite_id Continuation
  Downwards_acc Flambda Num_occurrences Or_unknown Simplified_expr
  Simplify_common.
From SimplifyPortAgainstModel Require Import FlambdaModelJoinOnRunsSpec
  FlambdaModelExitsSpec FlambdaModelJoinExitsSpec.
From SimplifyPortAgainstModel Require Import SimplifyJoinDefineSpec
  SimplifyJoinUseEnvSpec SimplifyJoinHandlerNoJoinSpec
  SimplifyJoinHandlerNoJoinStatesSpec SimplifyJoinHandlerNoJoinStatesProofs
  SimplifyJoinHandlerTextSpec.
From SimplifyPortAgainstModel Require Import SimplifyExprStateLawsSpec
  SimplifyExprInductionSpec.
From SimplifyPortAgainstModel Require Import SimplifyLetContToBodyTraceSpec
  SimplifyLetContToHandlerTraceSpec SimplifyLetContToKeptHandlerTraceSpec
  SimplifyLetContToEndTraceSpec SimplifyLetContClausesSpec
  SimplifyLetContRecursiveClausesSpec SimplifyLetContKeptClausesSpec
  SimplifyLetContKeptJoinClausesSpec SimplifyLetContKeptJoinClausesProofs
  SimplifyLetContKeptNoJoinSpec.
From SimplifyPortAgainstModel Require Import SimplifyCodesSpec
  SimplifyCodesDecl SimplifyStatesSpec SimplifyStatesProofs
  SimplifyReachedSpec SimplifyReachedProofs SimplifyDeclCallsSpec
  SimplifyTextCallsSpec SimplifyListTactics SimplifyHeldLawsSpec
  SimplifyHeldLawsProofs.
Import ListNotations.

(* ======================================================================== *)
(* 1. The landed statement at the declared call of a trace                  *)
(* ======================================================================== *)

Theorem kept_no_join_at_trace : kept_no_join_at_trace_statement.
Proof.
  intros starts Rs X Xs J Dv Dn tv vr tnm nmr Vs tenv tr o ht St Htexts
    Hgroups Hht Hhe Hasks.
  pose proof (reached_stays_laws list_of_record (simplify_start starts)
                (simplify_seed starts)) as L.
  destruct Hht as (_ & _ & _ & _ & Hend).
  unfold kept_end_holds in Hend. cbv zeta in Hend.
  destruct Hend as (henv1 & lt & tenv_h & ptypes & uc & Rjoin & _).
  destruct Hhe as (_ & _ & _ & Hok18 & Hheld18).
  destruct Hasks as (H2 & Hflag & Hextra & Hcalls & Hstart).
  (* The whole premise of the landed statement, at the state of the
     call of the join. *)
  held_split L.
  assert
    (Hheld :
       held St (hp_u18 (ht_prep ht))
         (@None (RHd.t * bool), hm_use_list (hp_mid (ht_prep ht)),
          hp_env_at_fork (ht_prep ht),
          hh_consts (hm_head (hp_mid (ht_prep ht))),
          th_params (bt_head tr), hp_lifted_epa (ht_prep ht)))
    by held_solve L.
  pose proof
    (proj2
       (port_handler_no_join_premise_parts St Rs X Xs J Dv Dn tv vr tnm nmr
          Vs None (hm_use_list (hp_mid (ht_prep ht)))
          (hp_env_at_fork (ht_prep ht))
          (hh_consts (hm_head (hp_mid (ht_prep ht))))
          (th_params (bt_head tr)) (hp_lifted_epa (ht_prep ht)) tenv
          (lo_params o) (lo_kinds o) (hp_u18 (ht_prep ht)))
       (conj Hgroups
          (conj Hok18
             (conj Hheld
                (conj H2 (conj Hflag (conj Hextra (conj Hcalls Hstart))))))))
    as Hprem.
  (* The landed statement, of the text; and the text returned what
     the declared call returned, read as the record of the text. *)
  pose proof
    (handler_no_join_machine starts Rs X Xs J Dv Dn tv vr tnm nmr Vs None None
       (hm_use_list (hp_mid (ht_prep ht))) false
       (hp_env_at_fork (ht_prep ht))
       (hh_consts (hm_head (hp_mid (ht_prep ht)))) (th_params (bt_head tr))
       (hp_lifted_epa (ht_prep ht)) tenv (lo_params o) (lo_kinds o)
       (hh_n (hm_head (hp_mid (ht_prep ht)))) (hp_u18 (ht_prep ht)) Hprem)
    as Hwp.
  pose proof
    (text_compute_handler_env Htexts None None
       (hm_use_list (hp_mid (ht_prep ht))) false
       (hp_env_at_fork (ht_prep ht))
       (hh_consts (hm_head (hp_mid (ht_prep ht)))) (th_params (bt_head tr))
       (hp_lifted_epa (ht_prep ht))
       (hh_n (hm_head (hp_mid (ht_prep ht)))) (hp_u18 (ht_prep ht)))
    as Et.
  unfold join_computation in Rjoin.
  rewrite run_bind, Rjoin, run_ret in Et.
  unfold wp, ends in Hwp. rewrite <- Et in Hwp.
  destruct Hwp as (_ & _ & target & Hreads & Hmade).
  exists target. split; [exact Hreads | exact Hmade].
Qed.

(* ======================================================================== *)
(* 2. The clause with no join gives the clause with the environment said    *)
(* ======================================================================== *)

Theorem let_cont_kept_no_join_asks_gives : let_cont_kept_no_join_asks_gives_statement.
Proof.
  intros starts Rs X Xs J Dv Dn tv vr tnm nmr Vs Ss Wks good covered uses_of
    kept reads A St Htexts Hgroups s dacc tenv metadata_of expr k_m h_m body_m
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
  destruct (Htr tr E1 E2 E3 Hth Hte) as (Hc1 & Hc2 & Hc3 & o & Hb & Hab).
  split; [exact Hc1 | split; [exact Hc2 | split; [exact Hc3 | ]]].
  exists o. split; [exact Hb | ].
  intros s0' dacc0 se0 body'' Hok Hst Hpost.
  destruct (Hab s0' dacc0 se0 body'' Hok Hst Hpost)
    as (c1 & c2 & c3 & c4 & Hh).
  split; [exact c1 | split; [exact c2 | split; [exact c3 | ]]].
  split; [exact c4 | ].
  intros ht Hf Hht Hhe.
  destruct (Hh ht Hf Hht Hhe)
    as (applications & metadata_h & Hnj & Hus & Hstart & Hmd & Hrest).
  (* THE ENVIRONMENT THAT THE JOIN ANSWERED HAS [handler_made], by the
     landed statement. *)
  destruct
    (kept_no_join_at_trace starts Rs X Xs J Dv Dn tv vr tnm nmr Vs tenv tr o
       ht Htexts Hgroups Hht Hhe Hnj)
    as (target & Hreads & Hmade).
  destruct (Hrest target Hreads Hmade) as (r1 & r2 & r3 & rA & r5).
  pose proof Hnj as (_ & _ & _ & _ & (_ & _ & _ & _ & Hfresh)).
  pose proof Hmade as (Hkept & _ & Hterms & _).
  exists target, metadata_h.
  split.
  { right. exists applications.
    split; [exact Hus | split; [exact Hfresh | split; [exact Hmade | ]]].
    exact Hstart. }
  split; [exact Hkept | ].
  split.
  { intros sm Hsm. apply (proj2 (Hterms sm)). right. exact Hsm. }
  split; [exact r1 | split; [exact r2 | ]].
  split; [exact (proj1 Hkept) | ].
  split; [exact r3 | split; [exact rA | split; [exact Hmd | exact r5]]].
Qed.

Theorem let_cont_kept_no_join_asks_gives_kept : let_cont_kept_no_join_asks_gives_kept_statement.
Proof.
  intros starts Rs X Xs J Dv Dn tv vr tnm nmr Vs Ss Wks good covered uses_of
    kept reads A St Htexts Hgroups Hcf Hug s dacc tenv metadata_of expr k_m h_m
    body_m Hclause.
  exact
    (let_cont_kept_join_asks_gives starts Rs Xs Ss Wks good covered uses_of
       kept reads A Hcf Hug s dacc tenv metadata_of expr k_m h_m body_m
       (let_cont_kept_no_join_asks_gives starts Rs X Xs J Dv Dn tv vr tnm nmr
          Vs Ss Wks good covered uses_of kept reads A Htexts Hgroups s dacc
          tenv metadata_of expr k_m h_m body_m Hclause)).
Qed.

(* ======================================================================== *)
(* 3. The clause with no join is monotone                                   *)
(* ======================================================================== *)

Theorem let_cont_kept_no_join_asks_monotone : let_cont_kept_no_join_asks_monotone_statement.
Proof.
  intros St Rs X Xs J Dv tv vr Ss Wks good covered uses_of kept reads A A' HA
    s dacc tenv metadata_of expr k_m h_m body_m [Hnouse Hnest].
  split; [exact Hnouse | ].
  intros n0 s0 Hok0 Hst0 Hx0. specialize (Hnest n0 s0 Hok0 Hst0 Hx0).
  unfold wp, ends in Hnest |- *.
  destruct (run (SimplifyPort.decl.Flambda.Expr.descr expr) n0 s0)
    as [d s1 | e s1 | ]; [ | exact I | exact I].
  intros handler occ traps cbl dtu n Ed.
  destruct (Hnest handler occ traps cbl dtu n Ed) as [Hrec Htr].
  split; [exact Hrec | ].
  intros tr E1 E2 E3 Hth Hte.
  destruct (Htr tr E1 E2 E3 Hth Hte) as (Hc1 & Hc2 & Hc3 & o & Hb & Hab).
  split; [exact Hc1 | split; [exact Hc2 | split; [exact Hc3 | ]]].
  exists o. split.
  - destruct Hb
      as (b1 & b2 & b3 & b4 & b5 & b6 & b7 & b8 & b9 & b10 & b11 & b12 & b13
          & bA & b15 & b16).
    exact
      (conj b1 (conj b2 (conj b3 (conj b4 (conj b5 (conj b6 (conj b7
         (conj b8 (conj b9 (conj b10 (conj b11 (conj b12 (conj b13
           (conj (HA _ _ _ _ _ _ bA) (conj b15 b16))))))))))))))).
  - intros s0' dacc0 se0 body'' Hok Hst Hpost.
    destruct (Hab s0' dacc0 se0 body'' Hok Hst Hpost)
      as (c1 & c2 & c3 & c4 & Hh).
    split; [exact c1 | split; [exact c2 | split; [exact c3 | ]]].
    split; [exact c4 | ].
    intros ht Hf Hht Hhe.
    destruct (Hh ht Hf Hht Hhe)
      as (applications & metadata_h & h1 & h2 & h3 & h4 & Hrest).
    exists applications, metadata_h.
    split; [exact h1 | split; [exact h2 | split; [exact h3 | ]]].
    split; [exact h4 | ].
    intros target Hreads Hmade.
    destruct (Hrest target Hreads Hmade) as (r1 & r2 & r3 & rA & r5).
    exact (conj r1 (conj r2 (conj r3 (conj (HA _ _ _ _ _ _ rA) r5)))).
Qed.
