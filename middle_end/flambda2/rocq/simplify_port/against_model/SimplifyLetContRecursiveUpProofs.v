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

(* CR mshinwell: the definition [rec_up_loop_calls] says calls of the
   local loop of the arm of a recursive group of
   [rebuild_continuation_handlers_loop] of Simplify_let_cont_expr.v
   (which begins at its line 1196; a turn goes through
   [rebuild_single_recursive_handler], line 1129) in the order of that
   text, by the stations of SimplifyLetContRecursiveRebuildCallsSpec.v:
   it is the fourth part of the statement of that file.
   Simplify_let_cont_expr.v follows
   middle_end/flambda2/simplify/simplify_let_cont_expr.ml (Git blob
   1e6776fc47b1065bac6f7441cda8d138509731a2; there the two functions
   begin at lines 836 and 788), a file under the compiler's licence
   (LGPL-2.1 with the special exception on linking, the file LICENSE at
   the root of this repository). The head above is the MIT head of this
   folder. Which notice should this file carry: the donor's head, this
   one, or both with separately scoped notices? *)

(* THE PROOF OF THE STATEMENT OF SimplifyLetContRecursiveUpSpec.v
   ([let_cont_rec_up]): the way up of a recursive [Let_cont], the
   case of the induction over a term.

   THE ORDER. 1. THE LOOP ([rec_up_loop], BY RECURSION ON THE LOOP'S
   FUEL): from a call of the loop that returned [out] at [s'], with what
   the clause asks there ([rec_up_loop_asks]) and [up_post] of each turn
   made so far, [out] and [s'] are what a run of the continuation of the
   loop returns, at the same fuel of the run, with what the clause asks
   there ([rec_up_k_asks]) and [up_post] of every turn; the lemma does
   not say that the loop called its continuation, nor how often. At a
   turn: the calls of the text ([rec_up_loop_calls]: what the theorem
   of SimplifyLetContRecursiveRebuildCallsSpec.v says of the loop),
   the hypothesis of the induction at the handler, two units of fuel
   below, and the next call one unit of the loop's fuel lower.
   2. The case: the data of the [Let_cont]; the calls of the way up
   ([rebuild_let_cont_recursive_calls]); the loop; the continuation
   of the loop; the hypothesis of the induction at an expression
   that reads as the rest, one unit below; the callback of the body's
   rebuilding; then [up_post] of what the [after_rebuild] is called
   on, from the clause of [asks_up] and the model's rule of the way
   up of a recursive [Let_cont] ([let_cont_rec_rebuilt]).

   The proofs name functions of the Rocq text of Simplify and write
   out none of them. ONE DEFINITION ([rec_up_loop_calls]) says calls
   of that text in their order, by the stations: the CR above is for
   it. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaMapSpec FlambdaValueSpec FlambdaSemanticsSpec FlambdaBindersSpec.
From OxCamlFlambda2Types Require Import FlambdaTypingEnv.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.Simplify_expr.
From SimplifyPort.decl Require Continuation Downwards_acc Flambda
  Simplified_expr Upwards_acc.
From SimplifyPortAgainstModel Require Import FlambdaModelExitsSpec
  FlambdaModelExitsProofs.
From SimplifyPortAgainstModel Require Import SimplifyExprInductionSpec
  SimplifyLetContRebuildCallsSpec SimplifyLetContUpClausesSpec
  SimplifyLetContRecursiveRebuildCallsSpec
  SimplifyLetContRecursiveRebuildCallsProofs
  SimplifyLetContRecursiveUpClausesSpec SimplifyLetContRecursiveUpSpec.
From SimplifyPortAgainstModel Require Import SimplifyCodesSpec
  SimplifyCodesDecl SimplifyStatesSpec SimplifyStatesProofs
  SimplifyReachedSpec SimplifyReachedProofs SimplifyTextCallsSpec.
Import ListNotations.

Local Abbreviation SEt := SimplifyPort.decl.Simplified_expr.t.
Local Abbreviation UAt := SimplifyPort.decl.Upwards_acc.t.
Local Abbreviation UEt := SimplifyPort.decl.Upwards_env.t.
Local Abbreviation REt := SimplifyPort.decl.Rebuilt_expr.t.
Local Abbreviation NOt := SimplifyPort.decl.Name_occurrences.t.
Local Abbreviation CMt := SimplifyPort.decl.Cost_metrics.t.
Local Abbreviation Kc := SimplifyPort.decl.Continuation.t.
Local Abbreviation BPs := SimplifyPort.decl.Bound_parameters.t.
Local Abbreviation EPAt :=
  SimplifyPort.decl.Continuation_extra_params_and_args.t.
Local Abbreviation RIDs := SimplifyPort.decl.Apply_cont_rewrite_id.Set_.t.
Local Abbreviation ar_type := SimplifyPort.decl.Simplify_common.after_rebuild.
Local Abbreviation HMAP := (KMu.t SEu.simplified_handler_).
Local Abbreviation RBS := (KLu.t LCu.rebuilt_handler).
Local Abbreviation group_type :=
  (list (continuation * continuation_handler)).
Local Abbreviation asks_up_type :=
  (ocaml_state -> UAt -> Typing_env.t -> SEt -> FlambdaModel.expr -> Prop).

(* ======================================================================== *)
(* 1. The loop                                                              *)
(* ======================================================================== *)

(* WHAT THE THEOREM OF THE CALLS SAYS OF THE LOOP
   ([rebuild_let_cont_recursive_calls_statement], its fourth part): a
   call of the loop that returned was at a fuel [More g'], and either
   took a handler, called [rebuild_expr] at [g] on it and, wherever
   the callback of that call returned, called the loop at [g']; or
   called its continuation. *)
Definition rec_up_loop_calls (g : fuel) (LOOP : up_loop_type) : Prop :=
  forall (fl : fuel) (uacc_l : UAt) (inv : option BPs) (remaining : HMAP)
    (rebuilt : RBS) (k : up_k_type) (p : nat) (x0 : ocaml_state)
    (r2 : REt * UAt) (t2 : ocaml_state),
    run (LOOP fl uacc_l inv remaining rebuilt k) p x0 = Returned r2 t2 ->
    exists g' : fuel,
      fl = More g'
      /\ ((exists (cont : Kc) (params : BPs) (sh : SEt) (ie ic : bool)
             (epa iepa : EPAt) (rids : RIDs) (remaining1 : HMAP)
             (x1 : ocaml_state) (uacc2 : UAt) (x2 : ocaml_state)
             (cbh : ar_type),
             rec_up_pick_station remaining p x0 cont params sh ie ic epa iepa
               rids remaining1 x1
             /\ rec_up_enter_station uacc_l p x1 uacc2 x2
             /\ run (SimplifyPort.Simplify_expr.rebuild_expr g sh uacc2 cbh)
                  p x2
                = Returned r2 t2
             /\ forall (re_h : REt) (uacc_h : UAt) (q : nat)
                  (y0 : ocaml_state) (r3 : REt * UAt) (t3 : ocaml_state),
                  run (cbh re_h uacc_h) q y0 = Returned r3 t3 ->
                  exists (rw : ACRu.t) (cont_inv variant : BPs)
                    (ch : REu.Continuation_handler.t) (re_h1 : REt)
                    (no_h : NOt) (cm_h : CMt) (uacc_x : UAt)
                    (y1 : ocaml_state) (inv1 : option BPs) (rebuilt1 : RBS)
                    (y : ocaml_state),
                    rec_up_exit_station cont ic re_h uacc_h q y0 rw cont_inv
                      variant ch re_h1 no_h cm_h uacc_x y1
                    /\ rec_up_next_station inv cont_inv cont
                         (rec_up_rebuilt ch re_h1 no_h cm_h) rebuilt q y1
                         inv1 rebuilt1 y
                    /\ run (LOOP g' uacc_x inv1 remaining1 rebuilt1 k) q y
                       = Returned r3 t3)
          \/ exists (ip : BPs) (x2 : ocaml_state),
               rec_up_last_station remaining inv p x0 ip x2
               /\ run (k ip rebuilt uacc_l) p x2 = Returned r2 t2).

(* THE LOOP, BY RECURSION ON ITS FUEL. *)
Lemma rec_up_loop (starts : run_start -> Prop) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings)
    (Ss : ocaml_state -> switch_readings) (Wks : ocaml_state -> in_work)
    (Us : ocaml_state -> up_readings)
    (Ws : ocaml_state -> rewrite_readings)
    (Is : ocaml_state -> inline_readings) (good : good_type)
    (covered : FlambdaModel.expr -> Prop) (answers_of : answers_of_type)
    (answers_ok : FlambdaModel.expr -> answers -> Prop)
    (acc_ok : ocaml_state -> UAt -> Prop) (asks_up : asks_up_type)
    (g : fuel) (s : ocaml_state) (uacc : UAt) (tenv : Typing_env.t)
    (names : list variable) (handlers_m : group_type)
    (body_m : FlambdaModel.expr) (after_in : answers) (n : nat) (no1 : NOt)
    (cm1 : CMt) (ue1 : UEt) (se_b : SEt) (LOOP : up_loop_type)
    (K : up_k_type) (out : REt * UAt) (s' : ocaml_state) :
  let St := record_states starts in
  up_at St Rs Xs Ss Wks Us Ws Is good answers_of answers_ok covered asks_up
    acc_ok (SimplifyPort.Simplify_expr.rebuild_expr g) ->
  rec_up_loop_calls g LOOP ->
  forall (fl : fuel) (hist : list rec_up_turn) (uacc_l : UAt)
    (inv : option BPs) (remaining : HMAP) (rebuilt : RBS)
    (xl : ocaml_state),
    ok St xl ->
    stays St s xl ->
    Forall (rec_up_turn_post St Xs Us good acc_ok after_in) hist ->
    rec_up_loop_asks St Rs Xs Ss Wks Us good covered answers_of answers_ok
      acc_ok asks_up s uacc tenv names handlers_m body_m after_in n no1 cm1
      ue1 se_b fl hist uacc_l inv remaining rebuilt xl ->
    run (LOOP fl uacc_l inv remaining rebuilt K) n xl = Returned out s' ->
    exists (hist' : list rec_up_turn) (xl' : ocaml_state) (ip : BPs)
      (rebuilt' : RBS) (uacc_k : UAt) (xk : ocaml_state),
      stays St s xl'
      /\ Forall (rec_up_turn_post St Xs Us good acc_ok after_in) hist'
      /\ rec_up_k_asks St Rs Xs Ss Wks Us good covered answers_of answers_ok
           acc_ok asks_up s uacc tenv names handlers_m body_m after_in n no1
           cm1 ue1 se_b hist' xl' ip rebuilt' uacc_k xk
      /\ run (K ip rebuilt' uacc_k) n xk = Returned out s'.
Proof.
  intros St IHu Hcalls.
  pose proof (reached_stays_laws list_of_record (simplify_start starts)
                (simplify_seed starts)) as L.
  fix IH 1.
  intros fl hist uacc_l inv remaining rebuilt xl Hok Hst Hhist Hasks Hrun.
  destruct (Hcalls fl uacc_l inv remaining rebuilt K n xl out s' Hrun)
    as (g' & E & Hcase).
  destruct fl as [ | g1]; [discriminate E | ].
  injection E as <-.
  cbn [rec_up_loop_asks] in Hasks. destruct Hasks as [Hturn Hlast].
  destruct Hcase as [Ht | Hl].
  - (* THE LOOP TOOK A HANDLER. *)
    destruct Ht
      as (cont & params & sh & ie & ic & epa & iepa & rids & remaining1 & x1
          & uacc2 & x2 & cbh & Hpick & Henter & Hrunh & Hcbh).
    destruct (Hturn cont params sh ie ic epa iepa rids remaining1 x1 uacc2 x2
                Hpick Henter)
      as (params_m & metadata & h_m & target & T1 & T2 & T3 & T4 & T5 & T6
          & T7 & T8 & T9 & T10 & T11 & T12).
    (* The hypothesis of the induction at the handler. *)
    destruct (IHu (inside_world target after_in h_m) sh uacc2 cbh n x2 out s'
                T2
                (conj T4
                   (conj T5 (conj T6 (conj T7 (conj T8 (conj T9
                      (conj T10 T11)))))))
                Hrunh)
      as (y0 & re_h & uacc_h & Hoky & Hsty & Hposty & Hcby).
    (* The callback of that call: the next call of the loop. *)
    destruct (Hcbh re_h uacc_h n y0 out s' Hcby)
      as (rw & cont_inv & variant & ch & re_h1 & no_h & cm_h & uacc_x & y1
          & inv1 & rebuilt1 & y & Hexit & Hnext & Hrun').
    pose
      (t :=
         {| ut_cont := cont; ut_k := cont_of (Xs x2) cont;
            ut_params := params_m; ut_metadata := metadata; ut_term := h_m;
            ut_target := target; ut_sh := sh; ut_x2 := x2;
            ut_uacc2 := uacc2; ut_y0 := y0; ut_re_h := re_h;
            ut_uacc_h := uacc_h |}).
    assert (Hpost : rec_up_turn_post St Xs Us good acc_ok after_in t)
      by exact Hposty.
    destruct (T12 y0 re_h uacc_h Hoky Hsty Hpost rw cont_inv variant ch re_h1
                no_h cm_h uacc_x y1 inv1 rebuilt1 y Hexit Hnext)
      as (Hoky' & Hsty' & Hnextasks).
    apply
      (IH g1 (hist ++ [t]) uacc_x inv1 remaining1 rebuilt1 y Hoky'
         (stays_trans St L _ _ _ Hst
            (stays_trans St L _ _ _ T3 (stays_trans St L _ _ _ Hsty Hsty'))));
      [ | exact Hnextasks | exact Hrun'].
    apply Forall_app. split; [exact Hhist | ].
    apply Forall_cons; [exact Hpost | exact (Forall_nil _)].
  - (* NO HANDLER IS LEFT. *)
    destruct Hl as (ip & x2 & Hlst & Hrunk).
    exists hist, xl, ip, rebuilt, uacc_l, x2.
    split; [exact Hst | split; [exact Hhist | split; [ | exact Hrunk]]].
    exact (Hlast ip x2 Hlst).
Qed.

(* ======================================================================== *)
(* 2. The case                                                              *)
(* ======================================================================== *)

Theorem let_cont_rec_up : let_cont_rec_up_statement.
Proof.
  intros starts Rs Xs Ss Wks Us Ws Is good covered uses_of kept reads asks
    answers_of answers_ok asks_up acc_ok St HX Hel Htext Hmade Hwork Hau.
  pose proof (reached_stays_laws list_of_record (simplify_start starts)
                (simplify_seed starts)) as L.
  intros f IH w se uacc ar n s out s' Hok Hpre H.
  destruct Hpre
    as (Hheld & [Hcov Hisr] & Hdata & Hasks & Hacc & Hans & Hansok & Hnames).
  destruct Hisr as (handlers_m & body_m & Eterm).
  rewrite Eterm in Hdata, Hasks, Hansok.
  cbn [term_data] in Hdata.
  apply Hwork in Hdata.
  destruct Hdata
    as (rest & t & r & c & atl & hsmap & oip & iep & se_b & Hse & Hseb & Db).
  destruct (Hau s uacc (uw_tenv w) se handlers_m body_m Hasks)
    as [Hclosed Hnest].
  (* THE CALLS OF THE WAY UP. *)
  destruct (rebuild_let_cont_recursive_calls (Xs s) f se uacc ar n s out s'
              rest t r c atl hsmap oip iep se_b (HX s) Hel Htext Hmade Hse
              Hseb H)
    as (g & g0 & no1 & cm1 & ue1 & uacc_r & v & LOOP & K & Ef & Hst1
        & Hrunl & Hcalls & HK).
  subst f.
  destruct (Hnest rest t r c atl hsmap oip iep se_b (uw_after w) (uw_names w)
              n no1 cm1 ue1 uacc_r v Hse Hseb Db Hans Hansok Hacc Hnames
              Hst1)
    as (Havoid & Hstable & Vok & Vst & Hloop).
  (* THE LOOP: the hypothesis of the induction at the handlers is two
     units of fuel below. *)
  pose proof (IH g (Below_more g (More g) (Below_one g))) as IHu_h.
  destruct (rec_up_loop starts Rs Xs Ss Wks Us Ws Is good covered answers_of
              answers_ok acc_ok asks_up g s uacc (uw_tenv w) (uw_names w)
              handlers_m body_m
              (rec_answers_inside handlers_m (uw_after w)) n no1 cm1 ue1
              se_b LOOP K out s' IHu_h Hcalls g0 [] uacc_r None hsmap
              KLu.empty v Vok Vst (Forall_nil _) (Hloop g0) Hrunl)
    as (hist & xl & ip & rebuilt & uacc_k & xk & Hs_l & Hposts & Hkasks
        & Hrunk).
  (* THE CONTINUATION OF THE LOOP. *)
  destruct (HK ip rebuilt uacc_k n xk out s' Hrunk)
    as (uacc_b & w2 & cb2 & Hst2 & Hrun2 & Hcb2).
  destruct (Hkasks uacc_b w2 Hst2)
    as (Wok & Wst & Wheld & Wcov & Wdata & WA & Wacc & Wans & Wansok
        & Wnames & N4).
  (* THE HYPOTHESIS OF THE INDUCTION AT THE BODY. *)
  pose proof (IH (More g) (Below_one (More g))) as IHu_b.
  destruct (IHu_b
              (inside_world (uw_tenv w)
                 (rec_answers_inside handlers_m (uw_after w)) body_m)
              se_b uacc_b cb2 n w2 out s' Wok
              (conj Wheld (conj Wcov (conj Wdata (conj WA (conj Wacc
                 (conj Wans (conj Wansok Wnames)))))))
              Hrun2)
    as (x0 & re_b & uacc_e0 & Xok & Xst & Hpost_b & Hrun_cb2).
  (* THE CALLBACK OF THE BODY'S REBUILDING. *)
  destruct (Hcb2 re_b uacc_e0 n x0 out s' Hrun_cb2)
    as (re_e & uacc_e & x & Hst3 & Hrun3).
  destruct (N4 x0 re_b uacc_e0 Xok Xst Hpost_b re_e uacc_e x Hst3)
    as (Eok & Est & Eheld & Eue & Ecd & Efl & Eacc & Eread).
  destruct Hpost_b as (_ & _ & _ & _ & body' & Hre & Hru & _ & Hnm).
  cbn [inside_world uw_tenv uw_after uw_term uw_names] in Hru, Hnm.
  destruct (Eread body' Hre Hru Hnm Hposts)
    as (handlers' & Hre' & Hnm' & Hclosed' & Hstat & Hnone & Hentries
        & Hreb).
  (* THE CALL OF THE [after_rebuild] GIVEN. *)
  exists x, re_e, uacc_e.
  split; [exact Eok | ].
  split.
  { apply (stays_trans St L _ _ _ Hs_l).
    apply (stays_trans St L _ _ _ Wst).
    exact (stays_trans St L _ _ _ Xst Est). }
  split; [ | exact Hrun3].
  split; [exact Eheld | split; [exact Eue | ]].
  split; [exact Ecd | split; [exact Efl | ]].
  exists (Let_cont_recursive handlers' body').
  split; [exact Hre' | split; [ | split; [exact Eacc | exact Hnm']]].
  rewrite Eterm.
  apply
    (let_cont_rec_rebuilt good (uw_tenv w) (up_target_after hist)
       (uw_after w) handlers_m handlers' body_m body' Hclosed Hclosed' Hstat
       Hnone).
  - intros k Hk. apply Havoid. intro E. exact (Hk (Hnone k E)).
  - intros k params_m metadata h_m Hlk _.
    exact (Hstable k params_m metadata h_m Hlk).
  - exact Hentries.
  - exact Hru.
  - exact Hreb.
Qed.
