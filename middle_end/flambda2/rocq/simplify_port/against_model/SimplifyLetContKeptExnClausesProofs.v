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

(* THE PROOF OF THE STATEMENT OF SimplifyLetContKeptExnClausesSpec.v:
   the clause of [asks] at a [Let_cont] that is not recursive and
   whose handler is an exception handler that is kept and stays one
   gives more of a larger predicate
   ([let_cont_kept_exn_asks_monotone]). It is the proof of
   [let_cont_kept_asks_monotone]
   (SimplifyLetContKeptClausesProofs.v), by its steps, with one
   condition more.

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
  Num_occurrences Or_unknown Simplified_expr Simplify_common.
From SimplifyPortAgainstModel Require Import FlambdaModelExitsSpec.
From SimplifyPortAgainstModel Require Import SimplifyExprStateLawsSpec
  SimplifyExprInductionSpec.
From SimplifyPortAgainstModel Require Import SimplifyLetContToBodyTraceSpec
  SimplifyLetContToHandlerTraceSpec SimplifyLetContToKeptHandlerTraceSpec
  SimplifyLetContToEndTraceSpec SimplifyLetContClausesSpec
  SimplifyLetContRecursiveClausesSpec SimplifyLetContKeptClausesSpec
  SimplifyLetContToKeptExnHandlerTraceSpec SimplifyLetContToEndExnTraceSpec
  SimplifyLetContKeptExnClausesSpec.
(* The names of the states, last. *)
From SimplifyPortAgainstModel Require Import SimplifyStatesSpec
  SimplifyCodesDecl SimplifyReachedSpec SimplifyTextCallsSpec.
Import ListNotations.

(* ======================================================================== *)
(* 1. The clause is monotone                                                *)
(* ======================================================================== *)

Theorem let_cont_kept_exn_asks_monotone : let_cont_kept_exn_asks_monotone_statement.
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
      as (c1 & c2 & c3 & c4 & c5 & Hh).
    split; [exact c1 | split; [exact c2 | split; [exact c3 | ]]].
    split; [exact c4 | split; [exact c5 | ]].
    intros ht Hf Hht Hhe.
    destruct (Hh ht Hf Hht Hhe)
      as (target & metadata_h & h1 & h2 & h3 & h4 & h5 & h6 & h7 & hA & h9
          & h10).
    exists target, metadata_h.
    exact
      (conj h1 (conj h2 (conj h3 (conj h4 (conj h5 (conj h6 (conj h7
         (conj (HA _ _ _ _ _ _ hA) (conj h9 h10))))))))).
Qed.
