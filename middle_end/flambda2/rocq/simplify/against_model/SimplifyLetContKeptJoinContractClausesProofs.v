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
   SimplifyLetContKeptJoinContractClausesSpec.v
   ([let_cont_kept_join_contract_asks_gives],
   [let_cont_kept_join_contract_asks_monotone]).

   They are the proofs of SimplifyLetContKeptJoinClausesProofs.v, by
   their steps. THE FIRST goes down the nest as the proof of the
   monotony does, to the call on the handler. There: the
   continuation made is held where the first trace ends; the body's
   [down_post] has the exits of the body by it, shown of the uses
   recorded, which are the applications; and two theorems give
   [exits_admit], one for each side:
   [join_contract_of_uses_reversed_admits]
   (SimplifyLetContKeptJoinContractProofs.v) and
   [handler_made_admits] (SimplifyLetContKeptJoinProofs.v).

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
  FlambdaModelExitsSpec FlambdaModelJoinExitsSpec
  FlambdaModelJoinContractSpec FlambdaModelJoinContractExitsSpec.
From SimplifyPortAgainstModel Require Import SimplifyJoinDefineSpec
  SimplifyJoinUseEnvSpec SimplifyJoinHandlerNoJoinSpec.
From SimplifyPortAgainstModel Require Import SimplifyExprStateLawsSpec
  SimplifyExprInductionSpec.
From SimplifyPortAgainstModel Require Import SimplifyLetContToBodyTraceSpec
  SimplifyLetContToHandlerTraceSpec SimplifyLetContToKeptHandlerTraceSpec
  SimplifyLetContToEndTraceSpec SimplifyLetContClausesSpec
  SimplifyLetContRecursiveClausesSpec SimplifyLetContKeptClausesSpec
  SimplifyLetContKeptJoinSpec SimplifyLetContKeptJoinProofs
  SimplifyLetContKeptJoinClausesSpec SimplifyLetContKeptJoinContractSpec
  SimplifyLetContKeptJoinContractProofs
  SimplifyLetContKeptJoinContractClausesSpec.
From SimplifyPortAgainstModel Require Import SimplifyCodesSpec
  SimplifyCodesDecl SimplifyStatesSpec SimplifyStatesProofs
  SimplifyReachedSpec SimplifyReachedProofs SimplifyDeclCallsSpec
  SimplifyTextCallsSpec SimplifyListTactics SimplifyHeldLawsSpec
  SimplifyHeldLawsProofs.
Import ListNotations.

Local Abbreviation RIt := SimplifyPort.decl.Apply_cont_rewrite_id.t.

(* ======================================================================== *)
(* 1. The clause with the contract gives the clause of the kept form        *)
(* ======================================================================== *)

Theorem let_cont_kept_join_contract_asks_gives : let_cont_kept_join_contract_asks_gives_statement.
Proof.
  intros starts Rs Xs Ss Wks good covered uses_of kept reads A St Hcf Hug s
    dacc tenv metadata_of expr k_m h_m body_m [Hnouse Hnest].
  pose proof (reached_stays_laws list_of_record (simplify_start starts)
                (simplify_seed starts)) as L.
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
  (* The continuation made is held where the first trace ends. *)
  pose proof Hte as (Tok & Tst & Theld1 & Theld2).
  held_split L.
  assert (Hheld_k : held St (bt_t26 tr) (th_cont (bt_head tr)))
    by held_solve L.
  destruct Hb
    as (Bvar & Bk & Bnd & Bmk & Bmsk & Bcovb & Bcovh & Breads & Bclosed
        & Bscope & Bwf & Benv & Buses & Basks & Bmd & Bmdo).
  intros s0' dacc0 se0 body'' Hok Hst Hpost.
  destruct (Hab s0' dacc0 se0 body'' Hok Hst Hpost)
    as (c1 & c2 & c3 & c4 & Hh).
  split; [exact c1 | split; [exact c2 | split; [exact c3 | ]]].
  split; [exact c4 | ].
  intros ht Hf Hht Hhe.
  destruct (Hh ht Hf Hht Hhe)
    as (target & metadata_h & Hj & h2 & h3 & h4 & h5 & h6 & h7 & hA & h9
        & h10).
  exists target, metadata_h.
  split;
    [ | exact
          (conj h2 (conj h3 (conj h4 (conj h5 (conj h6 (conj h7
             (conj hA (conj h9 h10))))))))].
  (* THE EXITS OF THE BODY BY THE CONTINUATION MADE GIVE THE HANDLER THE
     TARGET ([exits_admit]), from the exits that the body's
     [down_post] has. *)
  destruct Hpost as (_ & _ & Hexits_b & _ & _).
  cbn [body_world dw_term dw_tenv dw_old dw_metadata_of] in Hexits_b.
  destruct (Hexits_b (th_cont (bt_head tr)) Hheld_k)
    as (new_k & Hu_k & He_k & Hkn_k).
  rewrite (Hcf (bt_t26 tr) s0' (th_cont (bt_head tr)) Hst Hheld_k), Bk, Bmd
    in He_k.
  rewrite app_nil_r in Hu_k.
  destruct Hj as [Hj | Hj].
  - (* A join that has the contract. *)
    destruct Hj
      as (applications & ids & use_ms & avoid & inputs & Hus & Hfresh
          & Hdef & Hwfs & Hmade & Hlen & Einp & Hjoin & Htg).
    pose proof (Hus _ Hu_k) as Eus. subst new_k.
    assert (Hknow : uses_know tenv applications).
    { unfold uses_know in Hkn_k |- *. apply Forall_rev in Hkn_k.
      rewrite rev_involutive in Hkn_k. exact Hkn_k. }
    intros outers Hok_o.
    exact
      (join_contract_of_uses_reversed_admits good RIt avoid tenv (lo_k o)
         (lo_params o) (lo_kinds o) (lo_metadata o) body'' applications ids
         use_ms inputs target outers Bwf Bnd Hfresh Bmk Bmsk He_k Hknow Hdef
         Hwfs Hmade Hlen Einp Hjoin Htg Hok_o).
  - (* No join. *)
    destruct Hj as (applications & Hus & Hfresh & Hmade & Hstart).
    pose proof (Hus _ Hu_k) as Eus. subst new_k.
    intros outers Hok_o.
    exact
      (handler_made_admits good tenv (lo_k o) (lo_params o) (lo_kinds o)
         (lo_metadata o) body'' applications target outers Hug Bwf Hfresh
         Bmk Bmsk He_k Hmade Hstart Hok_o).
Qed.

(* ======================================================================== *)
(* 2. The clause with the contract is monotone                              *)
(* ======================================================================== *)

Theorem let_cont_kept_join_contract_asks_monotone : let_cont_kept_join_contract_asks_monotone_statement.
Proof.
  intros St Rs Xs Ss Wks good covered uses_of kept reads A A' HA s dacc tenv
    metadata_of expr k_m h_m body_m [Hnouse Hnest].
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
      as (target & metadata_h & h1 & h2 & h3 & h4 & h5 & h6 & h7 & hA & h9
          & h10).
    exists target, metadata_h.
    exact
      (conj h1 (conj h2 (conj h3 (conj h4 (conj h5 (conj h6 (conj h7
         (conj (HA _ _ _ _ _ _ hA) (conj h9 h10))))))))).
Qed.
