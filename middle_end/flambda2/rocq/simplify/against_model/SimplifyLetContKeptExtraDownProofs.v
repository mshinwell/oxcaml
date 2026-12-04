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

(* THE PROOFS OF THE STATEMENTS OF SimplifyLetContKeptExtraDownSpec.v
   ([let_cont_kept_extra_down_run], [let_cont_extra_both_down]).

   THE ORDER. 1. Of the model: the exits of the [Let_cont] by another
   continuation, with a list of outer places kept
   ([let_cont_kept_extra_exits], from the model's
   [let_cont_masked_exits_shown] and [outers_known_more]). 2. One
   run. 3. The case with the two forms: the clause that [asks]
   gives is one or the other; the run of the inlined form
   ([let_cont_down_run], SimplifyLetContBothDownProofs.v), or the
   run of 2.

   THE PROOF OF THE RUN IS THE TEXT OF THE PROOF OF
   [let_cont_kept_down_run] (SimplifyLetContKeptDownProofs.v), by
   its bytes but in four places: the name of the nest that is
   unfolded; the extra parameters and what may be passed, which the
   clause gives at the call on the handler; the lemma of section 1
   in the place of [let_cont_kept_exits]; and [exits_admit_masked]
   taken at the variant of the handler that its [down_post] is of.

   This file follows no file of the compiler: it steps through the
   Rocq text of Simplify by the names of that text, and writes out no
   function of it. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaMapSpec FlambdaMapProofs FlambdaValueSpec FlambdaSemanticsSpec
  FlambdaApplyProofs FlambdaPrimitiveSpec FlambdaClosuresSpec
  FlambdaSubkindSpec FlambdaRangeSpec FlambdaAlphaSpec FlambdaNominalSpec
  FlambdaBindersSpec FlambdaContextSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaTypeWellFormedSpec FlambdaBindingTime
  FlambdaTypingEnv FlambdaTypingEnvSpec FlambdaTypingEnvInvariantSpec
  FlambdaTypingEnvKindedSpec FlambdaTypingEnvRefinementProofs FlambdaMeetSpec
  FlambdaMeetKeepsSpec FlambdaMeetEnvProofs FlambdaJoinSpec FlambdaJoinProofs.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.Simplify_expr SimplifyPort.Simplify_let_cont_expr.
From SimplifyPort.decl Require Continuation Downwards_acc Flambda
  Num_occurrences Or_unknown Simplified_expr Simplify_common
  Simplify_let_cont_expr.
From SimplifyPortAgainstModel Require Import FlambdaPortIntArithInvalidSpec
  FlambdaPortIntArithInvalidProofs FlambdaPortIntArithInvalidTermProofs
  SimplifyTactics FlambdaModelExitsSpec FlambdaModelExitsProofs
  FlambdaModelLetContExtraSpec FlambdaModelLetContExtraMaskedSpec
  FlambdaModelLetContExtraDownSpec FlambdaModelLetContExtraDownProofs
  FlambdaModelJoinExitsSpec SimplifyJoinEquationsProofs
  SimplifyJoinDefineProofs SimplifyJoinUseEnvProofs
  SimplifyJoinHandlerNoJoinProofs SimplifyApplyContProofs.
From SimplifyPortAgainstModel Require Import SimplifyExprStateLawsSpec
  SimplifyJoinUseEnvSpec SimplifyExprInductionSpec.
From SimplifyPortAgainstModel Require Import SimplifyLetContToBodyTraceSpec
  SimplifyLetContToBodyTraceProofs SimplifyLetContToHandlerTraceSpec
  SimplifyLetContToHandlerTraceProofs SimplifyLetContToKeptHandlerTraceSpec
  SimplifyLetContToKeptHandlerTraceProofs SimplifyLetContToEndTraceSpec
  SimplifyLetContToEndTraceProofs SimplifyLetContClausesSpec
  SimplifyLetContRecursiveClausesSpec SimplifyLetContKeptClausesSpec
  SimplifyLetContKeptExtraClausesSpec SimplifyLetContDownSpec
  SimplifyLetContDownProofs SimplifyLetContKeptDownSpec
  SimplifyLetContBothDownSpec SimplifyLetContBothDownProofs
  SimplifyLetContKeptExtraDownSpec.
From SimplifyPortAgainstModel Require Import SimplifyCodesSpec
  SimplifyCodesDecl SimplifyStatesSpec SimplifyStatesProofs
  SimplifyReachedSpec SimplifyReachedProofs SimplifyDeclCallsSpec
  SimplifyTextCallsSpec SimplifyListTactics SimplifyHeldLawsSpec
  SimplifyHeldLawsProofs.
Import ListNotations.

Local Abbreviation DAt := SimplifyPort.decl.Downwards_acc.t.
Local Abbreviation SEt := SimplifyPort.decl.Simplified_expr.t.
Local Abbreviation Kc := SimplifyPort.decl.Continuation.t.

(* ======================================================================== *)
(* 1. Of the model                                                          *)
(* ======================================================================== *)

(* THE EXITS OF THE [Let_cont] BY ANOTHER CONTINUATION, with a list of
   outer places kept: the model's rule of the way down for a handler
   that is judged with extra parameters
   ([let_cont_masked_exits_shown], FlambdaModelLetContExtraDownSpec.v),
   at the property with the list kept. [exits_admit_masked] holds of
   the body's exits by the continuation of the [Let_cont], at the
   environment of the handler and at that property, for every list;
   the body's and the handler's exits by [k0] are with the list. *)
Lemma let_cont_kept_extra_exits
    (good : Typing_env.t -> static_env -> env -> Prop)
    (tenv target : Typing_env.t) (k k0 : continuation)
    (params : list variable) (metadata metadata0 : handler_metadata)
    (handler body : expr) (extra : list variable)
    (passes : env -> FlambdaExitWorldSpec.exit_world -> list value -> Prop)
    (uses_body uses_handler : list (Typing_env.t * list simple))
    (outers : list (Typing_env.t * env)) :
  outers_known tenv outers ->
  typing_env_kept tenv target ->
  code_closed body = true ->
  (forall outers0 : list (Typing_env.t * env),
     outers_known tenv outers0 ->
     exits_admit_masked (within_all good outers0) (within_all good outers0)
       tenv body k params metadata handler extra passes target) ->
  exits_shown_all good tenv body k0 metadata0 uses_body ->
  exits_shown_all good target handler k0 metadata0 uses_handler ->
  exits_shown (within_all good outers) tenv
    (Let_cont_non_recursive k (Handler params metadata handler) body) k0
    metadata0 (uses_body ++ uses_handler).
Proof.
  intros Hok Hkept Hclosed Hadm Hb Hh.
  pose proof Hkept as (_ & _ & _ & Hkm).
  exact
    (let_cont_masked_exits_shown (within_all good outers) tenv target k k0
       params metadata metadata0 handler extra passes body uses_body
       uses_handler Hclosed (Hadm outers Hok) (Hb outers Hok)
       (Hh outers
          (outers_known_more tenv target outers
             (fun x => Hkm (Name_var x)) Hok))).
Qed.

(* ======================================================================== *)
(* 2. One run                                                               *)
(* ======================================================================== *)

Theorem let_cont_kept_extra_down_run : let_cont_kept_extra_down_run_statement.
Proof.
  intros starts Rs Xs Ss Wks Us Ws Is good covered uses_of kept reads asks
    answers_of answers_ok asks_up acc_ok St Hcf Htext Hflow Hfold Htypes f IH
    w dacc expr dtu n s out s' k_m h_m body_m Hok Hheld Eterm Rc Hfits Huses
    [Hnouse Ac] H.
  pose proof (reached_stays_laws list_of_record (simplify_start starts)
                (simplify_seed starts)) as L.
  held_split L.
  (* One fuel spent. *)
  destruct f as [ | f1].
  { cbn [SimplifyPort.Simplify_expr.simplify_expr] in H.
    exact (False_ind _ (run_out_inv _ _ _ _ H)). }
  cbn [SimplifyPort.Simplify_expr.simplify_expr] in H.
  (* [Expr.descr] answers a [Let_cont] that is not recursive. *)
  rstep L (k_descr_let_cont starts expr) in H as d s1 R1.
  destruct (later_ok_returned St s expr _ _ n s d s1 Rc Hok
              (stays_refl St L s) ltac:(assumption) R1)
    as (handler & occ & traps & cbl & Ed).
  subst d. rnorm H.
  assert (Hlc : held St s1 (lc_term handler occ traps cbl)).
  { exact (held_of_inverse list_of_record (simplify_start starts)
             (simplify_seed starts) (dcode_of Fd.expr_descr)
             (dcode_of Fd.Let_cont.t)
             (fun r => match r with Fd.Let_cont x1 => Some x1 | _ => None end)
             (Fd.Let_cont (lc_term handler occ traps cbl))
             (lc_term handler occ traps cbl) s1
             ltac:(in_values values_Flambda) ltac:(assumption)
             ltac:(assumption) eq_refl). }
  unfold papp1 in H. rret H.
  (* The declared [simplify_let_cont] as its text. *)
  pose proof (Htext f1 dacc handler occ traps cbl dtu n s1 out s'
                ltac:(assumption) ltac:(held_solve L) H)
    as Ht.
  clear H.
  (* THE FIRST PART OF THE WALK. *)
  pose (c := {| en_s := s; en_dacc := dacc; en_dtu := dtu |}).
  pose proof (later_ok_returned St s expr _ _ n s _ s1 Ac Hok
                (stays_refl St L s) ltac:(assumption) R1 handler occ traps
                cbl dtu n eq_refl)
    as Hq.
  cbv zeta in Hq. destruct Hq as [Hrec Htr].
  destruct (to_body_same_run starts c f1 handler occ traps cbl n s1 out s'
              Hrec ltac:(assumption) ltac:(assumption) ltac:(held_solve L)
              Ht)
    as (tr & En & Es1 & Elc & Hth & Hte & Hb).
  destruct (Htr tr En Es1 Elc Hth Hte)
    as (Hcr1 & Hcr2 & Hexn & o & Hbo & Hab).
  destruct Hbo
    as (Bvar & Bk & Bnd & Bmk & Bmsk & Bcovb & Bcovh & Breads & Bclosed
        & Bscope & Bwf & Benv & Buses & Basks & Bmd & Bmdo).
  pose proof Hte as (Tok & Tst & Theld1 & Theld2).
  cbn [en_s c] in Tst.
  held_split L.
  (* THE HYPOTHESIS OF THE INDUCTION AT THE BODY. *)
  pose proof (proj1 IH f1 (Below_one f1)) as IHd.
  assert
    (Hheld_b : held St (bt_t26 tr) (bt_dacc_body tr, th_body (bt_head tr)))
    by held_solve L.
  unfold body_computation, trace_call in Hb.
  cbn [btc_dacc btc_body btc_cb] in Hb.
  destruct (IHd (body_world (dw_tenv w) o) (bt_dacc_body tr)
              (th_body (bt_head tr)) (trace_callback c f1 tr) n (bt_t26 tr)
              out s' Tok
              (conj Hheld_b
                 (conj Bcovb (conj Breads (conj Benv (conj Hfits
                    (conj Buses Basks))))))
              Hb)
    as (s0 & dacc0 & se0 & Hok0 & Hst0 & Hpost0 & Hcb0).
  pose proof Hpost0 as (Hheld0 & body'' & Hvb & Hexits_b & Hkept_b & Hdata_b).
  (* The variant of the body that its [down_post] is of, named. *)
  assert
    (Hpa :
       down_post_at St Rs Xs Ss Wks good uses_of kept
         (body_world (dw_tenv w) o) (bt_t26 tr) (bt_dacc_body tr) s0 dacc0
         se0 body'')
    by exact (conj Hheld0 (conj Hvb (conj Hexits_b (conj Hkept_b Hdata_b)))).
  cbn [body_world dw_term dw_tenv dw_old dw_metadata_of] in Hexits_b,
    Hdata_b.
  (* THE SECOND PART OF THE WALK, on the arm of a handler that is
     kept. *)
  unfold kept_extra_after_body_asks in Hab. cbv zeta in Hab.
  rewrite En in Hab.
  destruct (Hab s0 dacc0 se0 body'' Hok0 Hst0 Hpa)
    as (C1 & C2 & C3 & C4 & Hh).
  destruct (to_kept_handler_same_run starts c f1 tr n dacc0 se0 s0 out s' Hth
              Hte Hcr1 Hcr2 Hflow Hfold Htypes Hexn C1 C2 C3 C4 Hok0 Hst0
              Hheld0 Hcb0)
    as (ht & Hhf & Hht & Hhe & Hhc).
  destruct (Hh ht Hhf Hht Hhe)
    as (target & metadata_h & extra & passes & Hadm & Hkept_tt & Hscope_tt
        & Hreadsh & Henvh & Hfitsh & Husesh & Hasksh & Hmdh & Hah).
  destruct Hhf as (_ & _ & _ & Fs0).
  destruct Hhe as (Hokh & Hsth & Hheldh & _ & _).
  rewrite Fs0 in Hsth.
  (* THE HYPOTHESIS OF THE INDUCTION AT THE HANDLER. *)
  unfold handler_computation, trace_handler_call in Hhc.
  cbn [htc_dacc htc_handler htc_cb htc_s] in Hhc.
  destruct (IHd (handler_world target o metadata_h) (ht_dacc_h ht)
              (th_hexpr (bt_head tr)) (trace_handler_callback c f1 tr ht) n
              (ht_u34 ht) out s' Hokh
              (conj Hheldh
                 (conj Bcovh (conj Hreadsh (conj Henvh (conj Hfitsh
                    (conj Husesh Hasksh))))))
              Hhc)
    as (s3 & dacc3 & se3 & Hok3 & Hst3 & Hpost3 & Hcb3).
  pose proof Hpost3
    as (Hheld3 & handler'' & Hvh & Hexits_h & Hkept_h & Hdata_h).
  cbn [handler_world dw_term dw_tenv dw_old dw_metadata_of] in Hexits_h,
    Hdata_h.
  (* THE THIRD PART OF THE WALK. *)
  unfold kept_after_handler_asks in Hah. cbv zeta in Hah. rewrite En in Hah.
  destruct (Hah s3 dacc3 se3 Hok3 Hst3 Hpost3) as (D1 & D2 & He).
  destruct (to_end_same_run c f1 tr ht n dacc3 se3 s3 out s' D1 D2 Hcb3)
    as (et & Hef & Het & Hec).
  pose proof (He et Hef Het) as Hend.
  unfold kept_end_asks in Hend. cbv zeta in Hend.
  destruct Hend as (Eok & Est & Eheld & Euses & Ekept & Edata).
  (* The states, in their order. *)
  assert (Hs_b : stays St s (bt_t26 tr)) by exact Tst.
  assert (Hs_0 : stays St s s0)
    by exact (stays_trans St L _ _ _ Hs_b Hst0).
  assert (Hs_h : stays St s (ht_u34 ht))
    by exact (stays_trans St L _ _ _ Hs_0 Hsth).
  assert (Hs_3 : stays St s s3)
    by exact (stays_trans St L _ _ _ Hs_h Hst3).
  assert (Hs_e : stays St s (hd_s (trace_end_handed et)))
    by exact (stays_trans St L _ _ _ Hs_3 Est).
  (* THE CALL OF THE [down_to_up] GIVEN. *)
  exists (hd_s (trace_end_handed et)), (hd_dacc (trace_end_handed et)),
    (hd_se (trace_end_handed et)).
  split; [exact Eok | split; [exact Hs_e | split; [ | exact Hec]]].
  split; [exact Eheld | ].
  exists (lo_term o handler'' body'').
  split; [ | split; [ | split]].
  - (* The variant. *)
    rewrite Eterm.
    apply (Alpha_trans _ _ _ Bvar). unfold lo_term.
    apply
      (Alpha_trans _
         (Let_cont_non_recursive (lo_k o)
            (Handler (lo_params o) (lo_metadata o) (lo_handler o)) body'')).
    + exact
        (Alpha_context
           (Let_cont_non_recursive_body (lo_k o)
              (Handler (lo_params o) (lo_metadata o) (lo_handler o)) Hole)
           (lo_body o) body'' Hvb).
    + exact
        (Alpha_context
           (Let_cont_non_recursive_handler (lo_k o) (lo_params o)
              (lo_metadata o) Hole body'')
           (lo_handler o) handler'' Hvh).
  - (* The uses and the exits, at a continuation held at the outer
       call. *)
    intros k Hk.
    assert (Hk_b : held St (bt_t26 tr) k)
      by exact (held_after starts s (bt_t26 tr) k Hok Hk Hs_b).
    assert (Hk_h : held St (ht_u34 ht) k)
      by exact (held_after starts s (ht_u34 ht) k Hok Hk Hs_h).
    destruct (Hexits_b k Hk_b) as (new_b & Hub & Heb & Hkb).
    destruct (Hexits_h k Hk_h) as (new_h & Huh & Heh & Hkh).
    rewrite (Hcf s s0 k Hs_0 Hk), (Bmdo k Hk) in Heb.
    rewrite (Hcf s s3 k Hs_3 Hk), (Hmdh k Hk) in Heh.
    exists (new_b ++ new_h). split; [ | split].
    + pose proof (Euses k _ _ Hk Hub Huh) as Hu.
      rewrite (app_nil_r new_b), (app_nil_r new_h) in Hu.
      rewrite (Hnouse k _ Hk (Huses k)), app_nil_r. exact Hu.
    + rewrite (Hcf s _ k Hs_e Hk).
      intros outers Hok_o.
      exact
        (let_cont_kept_extra_exits good (dw_tenv w) target (lo_k o)
           (cont_of (Xs s) k) (lo_params o) (lo_metadata o)
           (dw_metadata_of w k) handler'' body'' extra passes new_b new_h
           outers Hok_o Hkept_tt (Bclosed body'' Hvb)
           (fun outers0 Hko => Hadm outers0 handler'' Hko Hvh) Heb Heh).
    + unfold uses_know in Hkb, Hkh |- *.
      apply Forall_app. split; [exact Hkb | ].
      revert Hkh. apply Forall_impl. intros u0 [Hu1 Hu2].
      split;
        [exact (typing_env_kept_trans (dw_tenv w) target (fst u0) Hkept_tt
                  Hu1)
        | intros s0' Hs0'; exact (Hu2 s0' (Hscope_tt s0' Hs0'))].
  - (* What is kept. *)
    exact Ekept.
  - (* The data. *)
    exact (Edata handler'' Hvh Hdata_h).
Qed.

(* ======================================================================== *)
(* 3. The case with the two forms                                           *)
(* ======================================================================== *)

Theorem let_cont_extra_both_down : let_cont_extra_both_down_statement.
Proof.
  intros starts Rs Xs Ss Wks Us Ws Is good covered uses_of kept reads asks
    answers_of answers_ok asks_up acc_ok St Hcf Hug Htext Hflow Hfold Htypes
    Hrc Hac.
  intros f IH w dacc expr dtu n s out s' Hok Hpre H.
  destruct Hpre
    as (Hheld & [Hcov Hislc] & Hreads & Hacc & Hfits & Huses & Hasks).
  destruct Hislc as (k_m & h_m & body_m & Eterm).
  rewrite Eterm in Hreads, Hasks.
  pose proof (Hrc s expr _
                (ex_intro _ k_m (ex_intro _ h_m (ex_intro _ body_m eq_refl)))
                Hreads)
    as Rc.
  destruct (Hac s dacc (dw_tenv w) (dw_metadata_of w) expr k_m h_m body_m
              Hasks)
    as [Hone | Hkept].
  - exact
      (let_cont_down_run starts Rs Xs Ss Wks Us Ws Is good covered uses_of
         kept reads asks answers_of answers_ok asks_up acc_ok Hcf Hug Htext
         Hflow Hfold f IH w dacc expr dtu n s out s' k_m h_m body_m Hok Hheld
         Eterm Rc Hfits Huses Hone H).
  - exact
      (let_cont_kept_extra_down_run starts Rs Xs Ss Wks Us Ws Is good covered
         uses_of kept reads asks answers_of answers_ok asks_up acc_ok Hcf
         Htext Hflow Hfold Htypes f IH w dacc expr dtu n s out s' k_m h_m
         body_m Hok Hheld Eterm Rc Hfits Huses Hkept H).
Qed.
