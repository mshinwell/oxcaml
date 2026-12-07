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

(* THE PROOF OF THE STATEMENT OF
   SimplifyLetContRecursiveUpClausesSpec.v: the clause of [asks_up] at
   a recursive [Let_cont] gives more of a larger predicate
   ([let_cont_rec_asks_up_monotone]). The asks of the loop are by
   recursion on the loop's fuel, and so is their monotonicity
   ([rec_up_loop_asks_mono]).

   This file follows no file of the compiler. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaContainerTypesSpec FlambdaValueSpec FlambdaSemanticsSpec FlambdaBindersSpec.
From OxCamlFlambda2Types Require Import FlambdaTypingEnv.
From Simplify Require Import Port_monad Kit_laws.
Require Simplify.Simplify_expr Simplify.env.Upwards_acc.
From Simplify.decl Require Apply_cont_rewrite_id Bound_parameters
  Continuation Continuation_extra_params_and_args Cost_metrics
  Name_occurrences Rebuilt_expr Simplified_expr Upwards_acc Upwards_env.
From SimplifyAgainstModel Require Import FlambdaModelExitsSpec.
From SimplifyAgainstModel Require Import SimplifyExprInductionSpec
  SimplifyLetContRebuildCallsSpec SimplifyLetContUpClausesSpec
  SimplifyLetContRecursiveRebuildCallsSpec
  SimplifyLetContRecursiveUpClausesSpec.
(* The names of the states, last. *)
From SimplifyAgainstModel Require Import SimplifyStatesSpec
  SimplifyCodesDecl SimplifyReachedSpec SimplifyTextCallsSpec.
Import ListNotations.

Local Abbreviation SEt := Simplify.decl.Simplified_expr.t.
Local Abbreviation UAt := Simplify.decl.Upwards_acc.t.
Local Abbreviation UEt := Simplify.decl.Upwards_env.t.
Local Abbreviation NOt := Simplify.decl.Name_occurrences.t.
Local Abbreviation CMt := Simplify.decl.Cost_metrics.t.
Local Abbreviation BPs := Simplify.decl.Bound_parameters.t.
Local Abbreviation HMAP := (KMu.t SEu.simplified_handler_).
Local Abbreviation RBS := (KLu.t LCu.rebuilt_handler).
Local Abbreviation group_type :=
  (list (continuation * continuation_handler)).
Local Abbreviation asks_up_type :=
  (ocaml_state -> UAt -> Typing_env.t -> SEt -> FlambdaTermLanguage.expr -> Prop).
Local Abbreviation next_type :=
  (list rec_up_turn -> UAt -> option BPs -> HMAP -> RBS -> ocaml_state ->
   Prop).

(* The asks of a turn give more of a larger [A] and of a larger
   [next]. *)
Lemma rec_up_turn_asks_mono (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings)
    (Ss : ocaml_state -> switch_readings) (Wks : ocaml_state -> in_work)
    (Us : ocaml_state -> up_readings) (good : good_type)
    (covered : FlambdaTermLanguage.expr -> Prop) (answers_of : answers_of_type)
    (answers_ok : FlambdaTermLanguage.expr -> answers -> Prop)
    (acc_ok : ocaml_state -> UAt -> Prop) (A A' : asks_up_type) :
  (forall (s : ocaml_state) (uacc : UAt) (tenv : Typing_env.t) (se : SEt)
     (e_m : FlambdaTermLanguage.expr),
     A s uacc tenv se e_m -> A' s uacc tenv se e_m) ->
  forall (handlers_m : group_type) (after_in : answers) (n : nat)
    (hist : list rec_up_turn) (uacc_l : UAt) (inv : option BPs)
    (remaining : HMAP) (rebuilt : RBS) (xl : ocaml_state)
    (next next' : next_type),
    (forall (h : list rec_up_turn) (u : UAt) (i : option BPs) (rm : HMAP)
       (rb : RBS) (x : ocaml_state),
       next h u i rm rb x -> next' h u i rm rb x) ->
    rec_up_turn_asks St Rs Xs Ss Wks Us good covered answers_of answers_ok
      acc_ok A handlers_m after_in n hist uacc_l inv remaining rebuilt xl
      next ->
    rec_up_turn_asks St Rs Xs Ss Wks Us good covered answers_of answers_ok
      acc_ok A' handlers_m after_in n hist uacc_l inv remaining rebuilt xl
      next'.
Proof.
  intros HA handlers_m after_in n hist uacc_l inv remaining rebuilt xl next
    next' Hn H cont params sh ie ic epa iepa rids remaining1 x1 uacc2 x2 Hp
    He.
  destruct (H cont params sh ie ic epa iepa rids remaining1 x1 uacc2 x2 Hp
              He)
    as (params_m & metadata & h_m & target & H1 & H2 & H3 & H4 & H5 & H6
        & HAh & H8 & H9 & H10 & H11 & H12).
  exists params_m, metadata, h_m, target.
  refine
    (conj H1 (conj H2 (conj H3 (conj H4 (conj H5 (conj H6
       (conj (HA _ _ _ _ _ HAh) (conj H8 (conj H9 (conj H10
          (conj H11 _))))))))))).
  intros y0 re_h uacc_h t Hok Hst Hpost rw cont_inv variant ch re_h1 no_h
    cm_h uacc_x y1 inv1 rebuilt1 y Hex Hnx.
  destruct (H12 y0 re_h uacc_h Hok Hst Hpost rw cont_inv variant ch re_h1
              no_h cm_h uacc_x y1 inv1 rebuilt1 y Hex Hnx)
    as (K1 & K2 & K3).
  exact (conj K1 (conj K2 (Hn _ _ _ _ _ _ K3))).
Qed.

(* The asks where no handler is left give more of a larger [A]. *)
Lemma rec_up_k_asks_mono (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings)
    (Ss : ocaml_state -> switch_readings) (Wks : ocaml_state -> in_work)
    (Us : ocaml_state -> up_readings) (good : good_type)
    (covered : FlambdaTermLanguage.expr -> Prop) (answers_of : answers_of_type)
    (answers_ok : FlambdaTermLanguage.expr -> answers -> Prop)
    (acc_ok : ocaml_state -> UAt -> Prop) (A A' : asks_up_type) :
  (forall (s : ocaml_state) (uacc : UAt) (tenv : Typing_env.t) (se : SEt)
     (e_m : FlambdaTermLanguage.expr),
     A s uacc tenv se e_m -> A' s uacc tenv se e_m) ->
  forall (s : ocaml_state) (uacc : UAt) (tenv : Typing_env.t)
    (names : list variable) (handlers_m : group_type)
    (body_m : FlambdaTermLanguage.expr) (after_in : answers) (n : nat) (no1 : NOt)
    (cm1 : CMt) (ue1 : UEt) (se_b : SEt) (hist : list rec_up_turn)
    (xl : ocaml_state) (ip : BPs) (rebuilt : RBS) (uacc_k : UAt)
    (x2 : ocaml_state),
    rec_up_k_asks St Rs Xs Ss Wks Us good covered answers_of answers_ok
      acc_ok A s uacc tenv names handlers_m body_m after_in n no1 cm1 ue1
      se_b hist xl ip rebuilt uacc_k x2 ->
    rec_up_k_asks St Rs Xs Ss Wks Us good covered answers_of answers_ok
      acc_ok A' s uacc tenv names handlers_m body_m after_in n no1 cm1 ue1
      se_b hist xl ip rebuilt uacc_k x2.
Proof.
  intros HA s uacc tenv names handlers_m body_m after_in n no1 cm1 ue1 se_b
    hist xl ip rebuilt uacc_k x2 H uacc_b w Hb.
  destruct (H uacc_b w Hb)
    as (W1 & W2 & W3 & W4 & W5 & WA & W7 & W8 & W9 & W10 & W11).
  exact
    (conj W1 (conj W2 (conj W3 (conj W4 (conj W5
       (conj (HA _ _ _ _ _ WA) (conj W7 (conj W8 (conj W9
          (conj W10 W11)))))))))).
Qed.

(* The asks of the loop give more of a larger [A]: by recursion on the
   loop's fuel. *)
Lemma rec_up_loop_asks_mono (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings)
    (Ss : ocaml_state -> switch_readings) (Wks : ocaml_state -> in_work)
    (Us : ocaml_state -> up_readings) (good : good_type)
    (covered : FlambdaTermLanguage.expr -> Prop) (answers_of : answers_of_type)
    (answers_ok : FlambdaTermLanguage.expr -> answers -> Prop)
    (acc_ok : ocaml_state -> UAt -> Prop) (A A' : asks_up_type) :
  (forall (s : ocaml_state) (uacc : UAt) (tenv : Typing_env.t) (se : SEt)
     (e_m : FlambdaTermLanguage.expr),
     A s uacc tenv se e_m -> A' s uacc tenv se e_m) ->
  forall (s : ocaml_state) (uacc : UAt) (tenv : Typing_env.t)
    (names : list variable) (handlers_m : group_type)
    (body_m : FlambdaTermLanguage.expr) (after_in : answers) (n : nat) (no1 : NOt)
    (cm1 : CMt) (ue1 : UEt) (se_b : SEt) (fl : fuel)
    (hist : list rec_up_turn) (uacc_l : UAt) (inv : option BPs)
    (remaining : HMAP) (rebuilt : RBS) (xl : ocaml_state),
    rec_up_loop_asks St Rs Xs Ss Wks Us good covered answers_of answers_ok
      acc_ok A s uacc tenv names handlers_m body_m after_in n no1 cm1 ue1
      se_b fl hist uacc_l inv remaining rebuilt xl ->
    rec_up_loop_asks St Rs Xs Ss Wks Us good covered answers_of answers_ok
      acc_ok A' s uacc tenv names handlers_m body_m after_in n no1 cm1 ue1
      se_b fl hist uacc_l inv remaining rebuilt xl.
Proof.
  intros HA s uacc tenv names handlers_m body_m after_in n no1 cm1 ue1 se_b.
  fix IH 1.
  intros fl hist uacc_l inv remaining rebuilt xl H.
  destruct fl as [ | g']; [exact I | ].
  cbn [rec_up_loop_asks] in H |- *.
  destruct H as [H1 H2].
  split.
  - exact
      (rec_up_turn_asks_mono St Rs Xs Ss Wks Us good covered answers_of
         answers_ok acc_ok A A' HA handlers_m after_in n hist uacc_l inv
         remaining rebuilt xl _ _
         (fun h u i rm rb x K => IH g' h u i rm rb x K) H1).
  - intros ip x2 Hl.
    exact
      (rec_up_k_asks_mono St Rs Xs Ss Wks Us good covered answers_of
         answers_ok acc_ok A A' HA s uacc tenv names handlers_m body_m
         after_in n no1 cm1 ue1 se_b hist xl ip rebuilt uacc_l x2
         (H2 ip x2 Hl)).
Qed.

Theorem let_cont_rec_asks_up_monotone : let_cont_rec_asks_up_monotone_statement.
Proof.
  intros St Rs Xs Ss Wks Us good covered answers_of answers_ok acc_ok A A' HA
    s uacc tenv se handlers_m body_m [Hclosed Hnest].
  split; [exact Hclosed | ].
  intros rest t r c atl hsmap oip iep se_b after names n no1 cm1 ue1 uacc_r v
    Hse Hseb Db Hans Hansok Hacc Hnames Hst.
  destruct (Hnest rest t r c atl hsmap oip iep se_b after names n no1 cm1 ue1
              uacc_r v Hse Hseb Db Hans Hansok Hacc Hnames Hst)
    as (N1 & N2 & N3 & N4 & N5).
  refine (conj N1 (conj N2 (conj N3 (conj N4 _)))).
  intro g0.
  exact
    (rec_up_loop_asks_mono St Rs Xs Ss Wks Us good covered answers_of
       answers_ok acc_ok A A' HA s uacc tenv names handlers_m body_m
       (rec_answers_inside handlers_m after) n no1 cm1 ue1 se_b g0 [] uacc_r
       None hsmap KLu.empty v (N5 g0)).
Qed.
