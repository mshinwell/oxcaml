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

(* THE PROOFS OF THE STATEMENTS OF SimplifyLetContSymbolsClausesSpec.v.

   THE ORDER. 1. [use_made] gives [use_made_with] at no extra
   parameter and no symbol, and is given by it there
   ([use_made_gives_with], [use_made_with_none_gives]). 2. The clause
   of SimplifyLetContClausesSpec.v gives the clause with the symbols
   ([let_cont_asks_gives_symbols]), down the nest. 3. The monotony.

   This file follows no file of the compiler. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaValueSpec FlambdaSemanticsSpec FlambdaAlphaSpec FlambdaNominalSpec
  FlambdaBindersSpec FlambdaSubkindSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaBindingTime FlambdaTypingEnv FlambdaTypingEnvSpec
  FlambdaTypingEnvInvariantSpec FlambdaMeetSpec.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.Simplify_expr SimplifyPort.Simplify_let_cont_expr.
From SimplifyPort.decl Require Continuation Downwards_acc Flambda
  Num_occurrences Or_unknown Simplified_expr Simplify_common.
From SimplifyPortAgainstModel Require Import SimplifyExprStateLawsSpec
  SimplifyJoinUseEnvSpec SimplifyJoinHandlerOneUseMadeWithSpec
  SimplifyExprInductionSpec.
From SimplifyPortAgainstModel Require Import SimplifyLetContToBodyTraceSpec
  SimplifyLetContToHandlerTraceSpec SimplifyLetContToEndTraceSpec
  SimplifyLetContClausesSpec SimplifyLetContSymbolsClausesSpec.
(* The names of the states, last. *)
From SimplifyPortAgainstModel Require Import SimplifyStatesSpec
  SimplifyCodesDecl SimplifyReachedSpec SimplifyTextCallsSpec.
Import ListNotations.

(* ======================================================================== *)
(* 1. [use_made] is [use_made_with] at no extra parameter and no symbol     *)
(* ======================================================================== *)

Lemma use_made_gives_with
    (good : Typing_env.t -> static_env -> env -> Prop)
    (tenv_use : Typing_env.t) (params : list variable)
    (kinds : list (flambda_kind * param_subkind)) (args : list simple)
    (target : Typing_env.t) :
  use_made good tenv_use params kinds args target ->
  use_made_with good tenv_use params [] kinds args [] target.
Proof.
  intros (Hkept & Hnames & Hterms & Hshown).
  split; [exact Hkept | split; [ | split; [ | exact Hshown]]].
  - intro n. rewrite app_nil_r. split.
    + intro H. destruct (proj1 (Hnames n) H) as [Hp | Hu];
        [left; exact Hp | right; right; exact Hu].
    + intros [Hp | [(sym & ty & Hin & _) | Hu]].
      * exact (proj2 (Hnames n) (or_introl Hp)).
      * destruct Hin.
      * exact (proj2 (Hnames n) (or_intror Hu)).
  - intro s. rewrite app_nil_r. split.
    + intro H. destruct (proj1 (Hterms s) H) as [Hp | Hu];
        [left; exact Hp | right; right; exact Hu].
    + intros [Hp | [(sym & ty & Hin & _) | Hu]].
      * exact (proj2 (Hterms s) (or_introl Hp)).
      * destruct Hin.
      * exact (proj2 (Hterms s) (or_intror Hu)).
Qed.

Lemma use_made_with_none_gives
    (good : Typing_env.t -> static_env -> env -> Prop)
    (tenv_use : Typing_env.t) (params : list variable)
    (kinds : list (flambda_kind * param_subkind)) (args : list simple)
    (target : Typing_env.t) :
  use_made_with good tenv_use params [] kinds args [] target ->
  use_made good tenv_use params kinds args target.
Proof.
  intros (Hkept & Hnames & Hterms & Hshown).
  split; [exact Hkept | split; [ | split; [ | exact Hshown]]].
  - intro n. specialize (Hnames n). rewrite app_nil_r in Hnames. split.
    + intro H. destruct (proj1 Hnames H) as [Hp | [(sym & ty & Hin & _) | Hu]];
        [left; exact Hp | destruct Hin | right; exact Hu].
    + intros [Hp | Hu];
        [exact (proj2 Hnames (or_introl Hp))
        | exact (proj2 Hnames (or_intror (or_intror Hu)))].
  - intro s. specialize (Hterms s). rewrite app_nil_r in Hterms. split.
    + intro H. destruct (proj1 Hterms H) as [Hp | [(sym & ty & Hin & _) | Hu]];
        [left; exact Hp | destruct Hin | right; exact Hu].
    + intros [Hp | Hu];
        [exact (proj2 Hterms (or_introl Hp))
        | exact (proj2 Hterms (or_intror (or_intror Hu)))].
Qed.

(* ======================================================================== *)
(* 2. The clause of SimplifyLetContClausesSpec.v gives the clause with the  *)
(*    symbols                                                               *)
(* ======================================================================== *)

Theorem let_cont_asks_gives_symbols : let_cont_asks_gives_symbols_statement.
Proof.
  intros St Rs Xs Ss Wks good covered uses_of kept reads A s dacc tenv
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
  destruct (Htr tr E1 E2 E3 Hth Hte) as (Hc1 & Hc2 & o & Hb & Hab).
  split; [exact Hc1 | split; [exact Hc2 | ]].
  exists o. split; [exact Hb | ].
  intros s0' dacc0 se0 Hok Hst Hpost.
  destruct (Hab s0' dacc0 se0 Hok Hst Hpost) as (c1 & c2 & c3 & c4 & Hh).
  split; [exact c1 | split; [exact c2 | split; [exact c3 | ]]].
  split; [exact c4 | ].
  intros ht Hf Hht Hhe.
  destruct (Hh ht Hf Hht Hhe)
    as (tenv_use & args & target & metadata_h & h1 & h2 & h3 & hrest).
  exists tenv_use, args, [], target, metadata_h.
  exact
    (conj h1
       (conj h2
          (conj
             (use_made_gives_with good tenv_use (lo_params o) (lo_kinds o)
                args target h3)
             hrest))).
Qed.

(* ======================================================================== *)
(* 3. The clause is monotone                                                *)
(* ======================================================================== *)

Theorem let_cont_symbols_asks_monotone : let_cont_symbols_asks_monotone_statement.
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
      as (tenv_use & args & symbols & target & metadata_h & h1 & h2 & h3 & h4
          & h5 & h6 & h7 & hA & h9 & h10).
    exists tenv_use, args, symbols, target, metadata_h.
    exact
      (conj h1 (conj h2 (conj h3 (conj h4 (conj h5 (conj h6 (conj h7
         (conj (HA _ _ _ _ _ _ hA) (conj h9 h10))))))))).
Qed.
