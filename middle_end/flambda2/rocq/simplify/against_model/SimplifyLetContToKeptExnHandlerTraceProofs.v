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

(* CR mshinwell: ONE STEP OF EACH OF THE TWO PROOFS BELOW (a
   [replace]) WRITES OUT ONE ARGUMENT OF A CALL OF
   Simplify_let_cont_expr.v (the option of its line 2348, in
   [simplify_handlers]: the continuation, if the handler is an
   exception handler), to say that it is [Some] of the continuation
   where the handler is one. THE PROOF OF THE DEMOTED ARM ALSO WRITES
   OUT, in two assertions and at the step of [make_decisions], the
   [Non_recursive] argument of that call, the original argument types
   followed by the lifted-parameter argument types (its lines 2016
   to 2017 and 2024 to 2025). That file follows
   middle_end/flambda2/simplify/simplify_let_cont_expr.ml (Git blob
   1e6776fc47b1065bac6f7441cda8d138509731a2), a file under the
   compiler's licence (LGPL-2.1 with the special exception on linking,
   the file LICENSE at the root of this repository). The head above
   is the MIT head of this folder. Which notice should this file
   carry: the donor's head, this one, or both with separately scoped
   notices? *)

(* THE PROOFS OF THE TWO STATEMENTS OF
   SimplifyLetContToKeptExnHandlerTraceSpec.v: the second part of the
   walk of [simplify_let_cont] at a [Let_cont] that is not recursive,
   on the two arms of an exception handler that is kept.

   THE ORDER. 1. One declared call of the second arm that is in the
   list of record keeps the states of record
   ([DA.demote_exn_handler]). 2 and 3. The two walks: the text of
   [after_downwards_traversal_of_body], [simplify_handlers],
   [prepare_dacc_for_handlers] and [simplify_handler], taken apart
   call by call at the fuel of the run.

   TO THE CALL [DE.bump_current_level_scope] (1959) EACH WALK IS THAT
   OF A HANDLER THAT IS KEPT AND IS NO EXCEPTION HANDLER, by the text
   of its proof (SimplifyLetContToKeptHandlerTraceProofs.v,
   [to_kept_handler_same_run]). From there each takes the arm of
   line 1994 and then, by the premise that the handler is an
   exception handler and the condition on the join's answer, line
   2001 and the arm of line 2008, or line 2003 and the arm of line
   2011. From the call [DA.with_denv] (2043) each is again the walk
   of that proof. The lemmas of a declared call that keeps, of the
   sub-expressions taken whole and of the constants held are those
   of that file, of SimplifyLetContToHandlerTraceProofs.v and of
   SimplifyLetContToBodyTraceProofs.v, by name.

   THE LAST STEP OF EACH WALK is [exact]: there Rocq compares, by
   conversion, the call of the text that the walk has come to with
   the call of the statement, whose callback is made of the closures
   written out in SimplifyLetContToHandlerTextCopy.v.

   NO TACTIC IS DEFINED HERE. The walks use the tactics [rstep],
   [rret], [rsub] and [rnorm] of SimplifyLetContToBodyTraceProofs.v.

   This file follows no file of the compiler: it steps through the
   Rocq text of Simplify by the names of that text, and writes out no
   function of it; the CR above is for the two arguments that it
   writes out. *)

From Stdlib Require Import ZArith List Bool.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.Simplify_expr SimplifyPort.Simplify_let_cont_expr.
From SimplifyPort.decl Require Are_lifting_conts Bound_parameters
  Continuation Continuation_extra_params_and_args Continuation_uses
  Continuation_uses_env Downwards_acc Downwards_env Flambda Flambda2_types
  Flow Join_points Lifted_constant_state Lifted_cont_params List
  Non_recursive_handler One_continuation_use Original_handlers
  Replay_history Scope Simplified_expr Simplify_common
  Unbox_continuation_params.
From SimplifyPortAgainstModel Require Import
  SimplifyLetContToBodyTraceSpec.
From SimplifyPortAgainstModel Require Import SimplifyCodesSpec
  SimplifyCodesDecl SimplifyStatesSpec SimplifyStatesProofs
  SimplifyReachedSpec SimplifyReachedProofs SimplifyDeclCallsSpec
  SimplifyTextCallsSpec SimplifyCallSites SimplifyListTactics
  SimplifyHeldLawsSpec SimplifyHeldLawsProofs.
(* The proofs of the first part (its tactics, its lemmas of a run and
   five of its lemmas of section 2), then the files of this part,
   last. *)
From SimplifyPortAgainstModel Require Import
  SimplifyLetContToBodyTraceProofs SimplifyLetContToHandlerTextCopy
  SimplifyLetContToHandlerTraceSpec SimplifyLetContToHandlerTraceProofs
  SimplifyLetContToKeptHandlerTraceSpec
  SimplifyLetContToKeptHandlerTraceProofs
  SimplifyLetContToKeptExnHandlerTraceSpec.
Import ListNotations.

Module Fd := SimplifyPort.decl.Flambda.
Module RHd := SimplifyPort.decl.Replay_history.
Module SEd := SimplifyPort.decl.Simplified_expr.

(* ======================================================================== *)
(* 1. One declared call keeps                                               *)
(* ======================================================================== *)

Lemma k_demote (starts : run_start -> Prop) (dacc : DAd.t) (cont : Kd.t) :
  call_keeps (record_states starts) (dacc, cont)
    (DAd.demote_exn_handler dacc cont).
Proof.
  keeps_by (mk_call _ _ (fun p => DAd.demote_exn_handler (F p) (S p)))
    (dacc, cont)
    using (in_list calls_Downwards_acc).
Qed.

(* ======================================================================== *)
(* 2. The walk, where the handler stays an exception handler                *)
(* ======================================================================== *)

Theorem to_kept_exn_handler_same_run : to_kept_exn_handler_same_run_statement.
Proof.
  intros starts c f1 tr n dacc0 se0 s0 r s' St Htr Hend C1 C2 Kflow Kfold
    Cexn Cnl Cuses Csort Csingle Cesc Hok0 Hst0 Hheld0 H.
  pose proof (reached_stays_laws list_of_record (simplify_start starts)
                (simplify_seed starts)) as L.
  destruct Htr as (Hstart & Hto & _).
  destruct Hend as (Hok26 & Hst26 & Hh26a & Hh26b).
  pose proof (reached_grows_of_stays list_of_record (simplify_start starts)
                (simplify_seed starts) (bt_t26 tr) s0 Hok26 Hst0)
    as Hg0.
  held_split L.
  (* The two claims, each at its call of the first trace (the sixth
     and the seventh computation): the handlers of the data are the
     constructor [Non_recursive] of the record of the first trace. *)
  unfold trace_to_replay in Hto. cbv zeta in Hto.
  destruct Hto as (_ & _ & _ & _ & _ & T6 & T7 & _).
  pose proof (C1 _ _ T6) as E1.
  pose proof (C2 _ _ T7) as E2.
  assert (Eh : LC.handlers__ (trace_data tr)
               = OHd.Non_recursive (handler_original (bt_head tr))).
  { cbn [LC.handlers__ trace_data]. rewrite E2, E1. reflexivity. }
  (* What the record holds is held where the first trace ends: the
     record, then the handler. *)
  assert (Hnr : held St (bt_t26 tr) (handler_original (bt_head tr))).
  { exact (held_of_inverse list_of_record (simplify_start starts)
             (simplify_seed starts) (dcode_of OHd.t) (dcode_of NRHd.t)
             (fun x =>
                match x with
                | OHd.Non_recursive x1 => Some x1
                | _ => None
                end)
             (th_handlers (bt_head tr)) (handler_original (bt_head tr))
             (bt_t26 tr) ltac:(in_values values_Original_handlers) Hok26
             ltac:(assumption) ltac:(rewrite E2, E1; reflexivity)). }
  assert (Hhex : held St (bt_t26 tr) (th_hexpr (bt_head tr))).
  { exact (held_of_ret_call list_of_record (simplify_start starts)
             (simplify_seed starts) (dcode_of NRHd.t) (dcode_of Fd.Expr.t)
             NRHd.handler (handler_original (bt_head tr)) (bt_t26 tr)
             ltac:(in_values values_Non_recursive_handler) Hok26 Hnr). }
  (* Two declared constants. *)
  assert (Hemp : held St s0 LCPd.empty)
    by (apply (k_empty_held starts); assumption).
  assert (Hbpe : held St s0 BPd.empty)
    by (apply (k_bp_empty_held starts); assumption).
  (* [after_downwards_traversal_of_body]: one unit of fuel, one call,
     and the branch that is not "lifting out of". *)
  unfold trace_callback in H. revert H.
  destruct (fuel_of_nat (th_n (bt_head tr))) as [ | f2] eqn:Ef1; intro H;
    cbn [LC.after_downwards_traversal_of_body] in H;
    [exact (False_ind _ (run_out_inv _ _ _ _ H)) | ].
  rstep L (k_are_lifting starts dacc0) in H as alc u1 R1.
  pose proof (Cnl alc u1 R1) as Hnl.
  assert
    (Hwalk :
      run
        (LC.simplify_handlers f2
           (SimplifyPort.Simplify_expr.simplify_expr f1) (en_dtu c)
           (LC.denv_for_join (trace_data tr)) se0 (trace_data tr) dacc0)
        n u1
      = Returned r s').
  { destruct alc; [exact H | exact H | exact (False_ind _ Hnl)]. }
  clear H. rename Hwalk into H.
  (* [simplify_handlers]: one unit of fuel; three calls; the handler
     of the data; the uses of the continuation. *)
  destruct f2 as [ | f3]; cbn [LC.simplify_handlers] in H;
    [exact (False_ind _ (run_out_inv _ _ _ _ H)) | ].
  rstep L (k_get_and_clear starts dacc0) in H as p2 u2 R2.
  destruct p2 as [dacc1 consts]. held_split L. rnorm H.
  rstep L (k_cue starts dacc1) in H as cue u3 R3.
  rstep L (k_are_lifting starts dacc1) in H as prev u4 R4.
  rewrite Eh in H. rnorm H. rret H.
  unfold handler_original in H. rnorm H.
  rstep L (k_get_cont_uses starts cue (th_cont (bt_head tr))) in H
    as ou u5 R5.
  pose (hd :=
          {| hh_n := n; hh_dacc0 := dacc0; hh_se0 := se0; hh_s0 := s0;
             hh_alc := alc; hh_u1 := u1; hh_dacc1 := dacc1;
             hh_consts := consts; hh_u2 := u2; hh_cue := cue; hh_u3 := u3;
             hh_previous := prev; hh_u4 := u4 |}).
  assert (Hhs : head_start St tr hd).
  { unfold head_start. cbn [hd hh_s0 hh_dacc0 hh_se0].
    split; [exact Hok0 | split; [exact Hst0 | held_solve L]]. }
  assert (Hhh : head_holds hd).
  { unfold head_holds. cbv zeta.
    cbn [hd hh_n hh_dacc0 hh_s0 hh_alc hh_u1 hh_dacc1 hh_consts hh_u2
      hh_cue hh_u3 hh_previous hh_u4].
    repeat split; assumption. }
  assert (Hfrom : head_from hd n dacc0 se0 s0).
  { unfold head_from. cbn [hd hh_n hh_dacc0 hh_se0 hh_s0]. repeat split. }
  pose proof (Cuses hd ou u5 Hfrom Hhh R5) as Hou.
  destruct ou as [uses | ]; [ | exact (False_ind _ (Hou eq_refl))].
  rnorm H.
  pose proof (held_some_at St (dcode_of CUd.t) u5) as Hsome.
  assert (Huses : held St u5 uses).
  { apply (proj1 (Hsome uses)). assumption. }
  rstep L
    (k_think starts (th_is_exn (bt_head tr)) (th_cont (bt_head tr)) uses)
    in H as alc2 u6 R6.
  rstep L (k_with_alc starts dacc1 alc2) in H as dacc2 u7 R7.
  (* The test of the toplevel, whole. *)
  rsub in H as tl u8 R8.
  destruct (at_unit_toplevel_text_kept starts (th_denv_join (bt_head tr))
              (th_is_exn (bt_head tr)) (th_cont (bt_head tr)) cue n u7 tl u8
              ltac:(assumption) ltac:(held_solve L) ltac:(held_solve L)
              ltac:(held_solve L) R8)
    as (Hok8 & Hg8 & Hs8).
  rstep L (k_set_toplevel starts (th_denv_join (bt_head tr)) tl) in H
    as denv1 u9 R9.
  (* The mark of a cold handler, whole. *)
  rsub in H as denv2 u10 R10.
  destruct (mark_cold_text_kept starts (th_is_cold (bt_head tr)) denv1 n u9
              denv2 u10 ltac:(assumption) ltac:(held_solve L) R10)
    as (Hok10 & Hh10 & Hg10 & Hs10).
  rstep L (k_de_is_cold starts denv2) in H as cold u11 R11.
  rstep L (k_arg_types starts uses) in H as ats u12 R12.
  rstep L (k_get_uses starts uses) in H as ul u13 R13.
  pose (md :=
          {| hm_head := hd; hm_uses := uses; hm_u5 := u5; hm_alc := alc2;
             hm_u6 := u6; hm_dacc2 := dacc2; hm_u7 := u7; hm_toplevel := tl;
             hm_u8 := u8; hm_denv1 := denv1; hm_u9 := u9; hm_denv2 := denv2;
             hm_u10 := u10; hm_cold := cold; hm_u11 := u11;
             hm_arg_types := ats; hm_u12 := u12; hm_use_list := ul;
             hm_u13 := u13 |}).
  assert (Hmh : mid_holds tr md).
  { unfold mid_holds. cbv zeta.
    cbn [md hd hm_head hm_uses hm_u5 hm_alc hm_u6 hm_dacc2 hm_u7 hm_toplevel
      hm_u8 hm_denv1 hm_u9 hm_denv2 hm_u10 hm_cold hm_u11 hm_arg_types
      hm_u12 hm_use_list hm_u13 hh_n hh_dacc1 hh_cue hh_u4].
    repeat split; assumption. }
  (* The sort. *)
  rstep L (k_sort starts (th_cont (bt_head tr))) in H as srt u14 R14.
  pose proof (Csort md srt u14 Hfrom Hhh Hmh R14) as Es.
  subst srt.
  (* [prepare_dacc_for_handlers]: one unit of fuel; to the join. *)
  destruct f3 as [ | f4]; cbn [LC.prepare_dacc_for_handlers] in H;
    [ destruct (run_bind_inv _ _ _ _ _ _ H) as (? & ? & X & _);
      exact (False_ind _ (run_out_inv _ _ _ _ X))
    | ].
  rstep L (k_enter_handler starts LCPd.empty denv2) in H as eaf u15 R15.
  repeat rewrite run_bind_assoc in H.
  rsub in H as lepa u16 R16.
  destruct (lifting_text_kept starts LCPd.empty ul n u15 lepa u16 Kfold
              ltac:(assumption) ltac:(held_solve L) ltac:(held_solve L) R16)
    as (Hok16 & Hh16 & Hg16 & Hs16).
  rstep L (k_lcp_bound starts LCPd.empty) in H as lbp u17 R17.
  rstep L (k_append starts (th_params (bt_head tr)) lbp) in H as pil u18 R18.
  pose (pp :=
          {| hp_mid := md; hp_f4 := f4; hp_u14 := u14;
             hp_env_at_fork := eaf; hp_u15 := u15; hp_lifted_epa := lepa;
             hp_u16 := u16; hp_lifted_bp := lbp; hp_u17 := u17;
             hp_params_incl := pil; hp_u18 := u18 |}).
  assert (Hph : prep_holds tr pp).
  { unfold prep_holds. cbv zeta.
    cbn [pp md hd hp_mid hp_f4 hp_u14 hp_env_at_fork hp_u15 hp_lifted_epa
      hp_u16 hp_lifted_bp hp_u17 hp_params_incl hp_u18 hm_head hm_denv2
      hm_use_list hm_u13 hh_n].
    repeat split; assumption. }
  assert (Hok18 : ok St u18) by assumption.
  assert
    (Hh18 :
      held St u18
        (ul, eaf, consts, th_params (bt_head tr), lepa))
    by held_solve L.
  (* The join: its answer does not say "a single inlinable use". *)
  rstep L (k_join starts ul eaf consts (th_params (bt_head tr)) lepa) in H
    as jr u19 R19.
  pose proof (Csingle pp jr u19 Hfrom Hhh Hmh Hph R19) as Esi.
  assert (Hhenv : held St u19 (JPd.handler_env jr)).
  { exact (held_of_ret_call list_of_record (simplify_start starts)
             (simplify_seed starts) (dcode_of JPd.result) (dcode_of DEd.t)
             JPd.handler_env jr u19 ltac:(in_values values_Join_points)
             ltac:(assumption) ltac:(assumption)). }
  rstep L (k_typing_env starts dacc2) in H as tenv u20 R20.
  rstep L (k_car starts tenv) in H as car u21 R21.
  rstep L (k_with_car starts car (JPd.handler_env jr)) in H as henv0 u22 R22.
  rstep L (k_bump starts henv0) in H as henv1 u23 R23.
  rewrite Esi in H. rnorm H.
  (* THE HANDLER IS AN EXCEPTION HANDLER, a premise, AND THE
     CONTINUATION ESCAPES, by the condition: nothing is unboxed. *)
  pose proof (Cesc pp jr u19 Hfrom Hhh Hmh Hph R19) as Eesc.
  replace
    (if th_is_exn (bt_head tr) then Some (th_cont (bt_head tr)) else None)
    with (Some (th_cont (bt_head tr))) in H
    by (rewrite Cexn; reflexivity).
  rnorm H.
  rewrite Eesc in H. rnorm H.
  rret H.
  rstep L (k_do_not_unbox starts pil) in H as dec u26 R26.
  rret H.
  rstep L (k_with_denv starts dacc2 henv1) in H as dacc4 u27 R27.
  rret H.
  (* [simplify_handler]: at the fuel of [prepare_dacc_for_handlers],
     whose unit is already had. *)
  cbn [LC.simplify_handler] in H. unfold seq in H.
  rstep L (k_typing_env starts dacc4) in H as tenv2 u28 R28.
  rstep L (k_notify starts tenv2 (th_cont (bt_head tr))) in H as un u29 R29.
  destruct un.
  rstep L (k_cue starts dacc4) in H as cue4 u30 R30.
  rstep L (k_reset starts cue4) in H as cuer u31 R31.
  rstep L (k_with_cue starts dacc4 cuer) in H as dacc5 u32 R32.
  rstep L (k_append starts BPd.empty (th_params (bt_head tr))) in H
    as allp u33 R33.
  unfold papp4 in H. rret H.
  rsub in H as dacch u34 R34.
  destruct (Kflow dacc5 (th_cont (bt_head tr)) false true allp n u33 dacch
              u34 ltac:(assumption) ltac:(held_solve L) R34)
    as (Hok34 & Hh34 & Hg34 & Hs34).
  (* The second trace, and the call on the handler. The four fields
     of the record that this arm does not use are given values of the
     walk. *)
  exists
    {| ht_prep := pp; ht_join := jr; ht_u19 := u19; ht_tenv := tenv;
       ht_u20 := u20; ht_car := car; ht_u21 := u21; ht_henv0 := henv0;
       ht_u22 := u22; ht_henv := henv1; ht_u23 := u23; ht_alc := alc2;
       ht_u24 := u23; ht_dacc3 := dacc2; ht_u25 := u23;
       ht_decisions := dec; ht_u26 := u26; ht_dacc4 := dacc4;
       ht_u27 := u27; ht_tenv2 := tenv2; ht_u28 := u28; ht_u29 := u29;
       ht_cue4 := cue4; ht_u30 := u30; ht_cue_reset := cuer; ht_u31 := u31;
       ht_dacc5 := dacc5; ht_u32 := u32; ht_all_params := allp;
       ht_u33 := u33; ht_dacc_h := dacch; ht_u34 := u34 |}.
  split; [exact Hfrom | ].
  split.
  { unfold kept_exn_handler_trace_holds. cbv zeta.
    split; [exact Hhs | split; [exact Hhh | split; [exact Hmh | ]]].
    split; [exact Hph | ].
    unfold kept_exn_end_holds. cbv zeta.
    cbn [ht_prep ht_join ht_u19 ht_tenv ht_u20 ht_car ht_u21 ht_henv0 ht_u22
      ht_henv ht_u23 ht_alc ht_u24 ht_dacc3 ht_u25 ht_decisions ht_u26
      ht_dacc4 ht_u27 ht_tenv2 ht_u28 ht_u29 ht_cue4 ht_u30 ht_cue_reset
      ht_u31 ht_dacc5 ht_u32 ht_all_params ht_u33 ht_dacc_h ht_u34 pp md hd
      hp_mid hp_params_incl hp_u18 hm_head hm_dacc2 hh_n].
    repeat split; assumption. }
  split.
  { unfold handler_end_held. cbv zeta.
    cbn [ht_prep ht_u34 ht_dacc_h pp md hd hp_mid hp_u18 hp_env_at_fork
      hp_lifted_epa hm_head hm_use_list hh_s0 hh_consts].
    split; [assumption | split; [stays_chain L | split]];
      [held_solve L | split; [exact Hok18 | held_solve L]]. }
  exact H.
Qed.

(* ======================================================================== *)
(* 3. The walk, where the exception handler is demoted                      *)
(* ======================================================================== *)

Theorem to_kept_demoted_handler_same_run : to_kept_demoted_handler_same_run_statement.
Proof.
  intros starts c f1 tr n dacc0 se0 s0 r s' St Htr Hend C1 C2 Kflow Kfold
    Ktypes Cexn Cnl Cuses Csort Csingle Cesc Hok0 Hst0 Hheld0 H.
  pose proof (reached_stays_laws list_of_record (simplify_start starts)
                (simplify_seed starts)) as L.
  destruct Htr as (Hstart & Hto & _).
  destruct Hend as (Hok26 & Hst26 & Hh26a & Hh26b).
  pose proof (reached_grows_of_stays list_of_record (simplify_start starts)
                (simplify_seed starts) (bt_t26 tr) s0 Hok26 Hst0)
    as Hg0.
  held_split L.
  (* The two claims, each at its call of the first trace (the sixth
     and the seventh computation): the handlers of the data are the
     constructor [Non_recursive] of the record of the first trace. *)
  unfold trace_to_replay in Hto. cbv zeta in Hto.
  destruct Hto as (_ & _ & _ & _ & _ & T6 & T7 & _).
  pose proof (C1 _ _ T6) as E1.
  pose proof (C2 _ _ T7) as E2.
  assert (Eh : LC.handlers__ (trace_data tr)
               = OHd.Non_recursive (handler_original (bt_head tr))).
  { cbn [LC.handlers__ trace_data]. rewrite E2, E1. reflexivity. }
  (* What the record holds is held where the first trace ends: the
     record, then the handler. *)
  assert (Hnr : held St (bt_t26 tr) (handler_original (bt_head tr))).
  { exact (held_of_inverse list_of_record (simplify_start starts)
             (simplify_seed starts) (dcode_of OHd.t) (dcode_of NRHd.t)
             (fun x =>
                match x with
                | OHd.Non_recursive x1 => Some x1
                | _ => None
                end)
             (th_handlers (bt_head tr)) (handler_original (bt_head tr))
             (bt_t26 tr) ltac:(in_values values_Original_handlers) Hok26
             ltac:(assumption) ltac:(rewrite E2, E1; reflexivity)). }
  assert (Hhex : held St (bt_t26 tr) (th_hexpr (bt_head tr))).
  { exact (held_of_ret_call list_of_record (simplify_start starts)
             (simplify_seed starts) (dcode_of NRHd.t) (dcode_of Fd.Expr.t)
             NRHd.handler (handler_original (bt_head tr)) (bt_t26 tr)
             ltac:(in_values values_Non_recursive_handler) Hok26 Hnr). }
  (* Two declared constants. *)
  assert (Hemp : held St s0 LCPd.empty)
    by (apply (k_empty_held starts); assumption).
  assert (Hbpe : held St s0 BPd.empty)
    by (apply (k_bp_empty_held starts); assumption).
  (* [after_downwards_traversal_of_body]: one unit of fuel, one call,
     and the branch that is not "lifting out of". *)
  unfold trace_callback in H. revert H.
  destruct (fuel_of_nat (th_n (bt_head tr))) as [ | f2] eqn:Ef1; intro H;
    cbn [LC.after_downwards_traversal_of_body] in H;
    [exact (False_ind _ (run_out_inv _ _ _ _ H)) | ].
  rstep L (k_are_lifting starts dacc0) in H as alc u1 R1.
  pose proof (Cnl alc u1 R1) as Hnl.
  assert
    (Hwalk :
      run
        (LC.simplify_handlers f2
           (SimplifyPort.Simplify_expr.simplify_expr f1) (en_dtu c)
           (LC.denv_for_join (trace_data tr)) se0 (trace_data tr) dacc0)
        n u1
      = Returned r s').
  { destruct alc; [exact H | exact H | exact (False_ind _ Hnl)]. }
  clear H. rename Hwalk into H.
  (* [simplify_handlers]: one unit of fuel; three calls; the handler
     of the data; the uses of the continuation. *)
  destruct f2 as [ | f3]; cbn [LC.simplify_handlers] in H;
    [exact (False_ind _ (run_out_inv _ _ _ _ H)) | ].
  rstep L (k_get_and_clear starts dacc0) in H as p2 u2 R2.
  destruct p2 as [dacc1 consts]. held_split L. rnorm H.
  rstep L (k_cue starts dacc1) in H as cue u3 R3.
  rstep L (k_are_lifting starts dacc1) in H as prev u4 R4.
  rewrite Eh in H. rnorm H. rret H.
  unfold handler_original in H. rnorm H.
  rstep L (k_get_cont_uses starts cue (th_cont (bt_head tr))) in H
    as ou u5 R5.
  pose (hd :=
          {| hh_n := n; hh_dacc0 := dacc0; hh_se0 := se0; hh_s0 := s0;
             hh_alc := alc; hh_u1 := u1; hh_dacc1 := dacc1;
             hh_consts := consts; hh_u2 := u2; hh_cue := cue; hh_u3 := u3;
             hh_previous := prev; hh_u4 := u4 |}).
  assert (Hhs : head_start St tr hd).
  { unfold head_start. cbn [hd hh_s0 hh_dacc0 hh_se0].
    split; [exact Hok0 | split; [exact Hst0 | held_solve L]]. }
  assert (Hhh : head_holds hd).
  { unfold head_holds. cbv zeta.
    cbn [hd hh_n hh_dacc0 hh_s0 hh_alc hh_u1 hh_dacc1 hh_consts hh_u2
      hh_cue hh_u3 hh_previous hh_u4].
    repeat split; assumption. }
  assert (Hfrom : head_from hd n dacc0 se0 s0).
  { unfold head_from. cbn [hd hh_n hh_dacc0 hh_se0 hh_s0]. repeat split. }
  pose proof (Cuses hd ou u5 Hfrom Hhh R5) as Hou.
  destruct ou as [uses | ]; [ | exact (False_ind _ (Hou eq_refl))].
  rnorm H.
  pose proof (held_some_at St (dcode_of CUd.t) u5) as Hsome.
  assert (Huses : held St u5 uses).
  { apply (proj1 (Hsome uses)). assumption. }
  rstep L
    (k_think starts (th_is_exn (bt_head tr)) (th_cont (bt_head tr)) uses)
    in H as alc2 u6 R6.
  rstep L (k_with_alc starts dacc1 alc2) in H as dacc2 u7 R7.
  (* The test of the toplevel, whole. *)
  rsub in H as tl u8 R8.
  destruct (at_unit_toplevel_text_kept starts (th_denv_join (bt_head tr))
              (th_is_exn (bt_head tr)) (th_cont (bt_head tr)) cue n u7 tl u8
              ltac:(assumption) ltac:(held_solve L) ltac:(held_solve L)
              ltac:(held_solve L) R8)
    as (Hok8 & Hg8 & Hs8).
  rstep L (k_set_toplevel starts (th_denv_join (bt_head tr)) tl) in H
    as denv1 u9 R9.
  (* The mark of a cold handler, whole. *)
  rsub in H as denv2 u10 R10.
  destruct (mark_cold_text_kept starts (th_is_cold (bt_head tr)) denv1 n u9
              denv2 u10 ltac:(assumption) ltac:(held_solve L) R10)
    as (Hok10 & Hh10 & Hg10 & Hs10).
  rstep L (k_de_is_cold starts denv2) in H as cold u11 R11.
  rstep L (k_arg_types starts uses) in H as ats u12 R12.
  rstep L (k_get_uses starts uses) in H as ul u13 R13.
  pose (md :=
          {| hm_head := hd; hm_uses := uses; hm_u5 := u5; hm_alc := alc2;
             hm_u6 := u6; hm_dacc2 := dacc2; hm_u7 := u7; hm_toplevel := tl;
             hm_u8 := u8; hm_denv1 := denv1; hm_u9 := u9; hm_denv2 := denv2;
             hm_u10 := u10; hm_cold := cold; hm_u11 := u11;
             hm_arg_types := ats; hm_u12 := u12; hm_use_list := ul;
             hm_u13 := u13 |}).
  assert (Hmh : mid_holds tr md).
  { unfold mid_holds. cbv zeta.
    cbn [md hd hm_head hm_uses hm_u5 hm_alc hm_u6 hm_dacc2 hm_u7 hm_toplevel
      hm_u8 hm_denv1 hm_u9 hm_denv2 hm_u10 hm_cold hm_u11 hm_arg_types
      hm_u12 hm_use_list hm_u13 hh_n hh_dacc1 hh_cue hh_u4].
    repeat split; assumption. }
  (* The sort. *)
  rstep L (k_sort starts (th_cont (bt_head tr))) in H as srt u14 R14.
  pose proof (Csort md srt u14 Hfrom Hhh Hmh R14) as Es.
  subst srt.
  (* [prepare_dacc_for_handlers]: one unit of fuel; to the join. *)
  destruct f3 as [ | f4]; cbn [LC.prepare_dacc_for_handlers] in H;
    [ destruct (run_bind_inv _ _ _ _ _ _ H) as (? & ? & X & _);
      exact (False_ind _ (run_out_inv _ _ _ _ X))
    | ].
  rstep L (k_enter_handler starts LCPd.empty denv2) in H as eaf u15 R15.
  repeat rewrite run_bind_assoc in H.
  rsub in H as lepa u16 R16.
  destruct (lifting_text_kept starts LCPd.empty ul n u15 lepa u16 Kfold
              ltac:(assumption) ltac:(held_solve L) ltac:(held_solve L) R16)
    as (Hok16 & Hh16 & Hg16 & Hs16).
  rstep L (k_lcp_bound starts LCPd.empty) in H as lbp u17 R17.
  rstep L (k_append starts (th_params (bt_head tr)) lbp) in H as pil u18 R18.
  pose (pp :=
          {| hp_mid := md; hp_f4 := f4; hp_u14 := u14;
             hp_env_at_fork := eaf; hp_u15 := u15; hp_lifted_epa := lepa;
             hp_u16 := u16; hp_lifted_bp := lbp; hp_u17 := u17;
             hp_params_incl := pil; hp_u18 := u18 |}).
  assert (Hph : prep_holds tr pp).
  { unfold prep_holds. cbv zeta.
    cbn [pp md hd hp_mid hp_f4 hp_u14 hp_env_at_fork hp_u15 hp_lifted_epa
      hp_u16 hp_lifted_bp hp_u17 hp_params_incl hp_u18 hm_head hm_denv2
      hm_use_list hm_u13 hh_n].
    repeat split; assumption. }
  assert (Hok18 : ok St u18) by assumption.
  assert
    (Hh18 :
      held St u18
        (ul, eaf, consts, th_params (bt_head tr), lepa))
    by held_solve L.
  (* The join: its answer does not say "a single inlinable use". *)
  rstep L (k_join starts ul eaf consts (th_params (bt_head tr)) lepa) in H
    as jr u19 R19.
  pose proof (Csingle pp jr u19 Hfrom Hhh Hmh Hph R19) as Esi.
  assert (Hhenv : held St u19 (JPd.handler_env jr)).
  { exact (held_of_ret_call list_of_record (simplify_start starts)
             (simplify_seed starts) (dcode_of JPd.result) (dcode_of DEd.t)
             JPd.handler_env jr u19 ltac:(in_values values_Join_points)
             ltac:(assumption) ltac:(assumption)). }
  rstep L (k_typing_env starts dacc2) in H as tenv u20 R20.
  rstep L (k_car starts tenv) in H as car u21 R21.
  rstep L (k_with_car starts car (JPd.handler_env jr)) in H as henv0 u22 R22.
  rstep L (k_bump starts henv0) in H as henv1 u23 R23.
  rewrite Esi in H. rnorm H.
  (* THE HANDLER IS AN EXCEPTION HANDLER, a premise, AND THE
     CONTINUATION DOES NOT ESCAPE, by the condition: the handler is
     demoted, and the text goes on as for a handler that is no
     exception handler. *)
  pose proof (Cesc pp jr u19 Hfrom Hhh Hmh Hph R19) as Eesc.
  replace
    (if th_is_exn (bt_head tr) then Some (th_cont (bt_head tr)) else None)
    with (Some (th_cont (bt_head tr))) in H
    by (rewrite Cexn; reflexivity).
  rnorm H.
  rewrite Eesc in H. rnorm H.
  rstep L (k_demote starts dacc2 (th_cont (bt_head tr))) in H as dacc3 ud Rd.
  rret H.
  (* The types of the arguments that the lifting adds, whole. *)
  repeat rewrite run_bind_assoc in H.
  rsub in H as lt u24 R24.
  destruct (Ktypes LCPd.empty ul n ud lt u24 ltac:(assumption)
              ltac:(held_solve L) R24)
    as (Hok24 & Hh24 & Hg24 & Hs24).
  rret H.
  assert (Hats : held St u24 ats) by held_solve L.
  assert (Happ : held St u24 (ats ++ lt)).
  { exact (held_app_at St
             (dcode_of
                (SimplifyPort.decl.Apply_cont_rewrite_id.Map.t
                   CUd.arg_at_use))
             u24 ats lt Hats Hh24). }
  assert (Hnonrec : held St u24 (UCP.Non_recursive (ats ++ lt))).
  { exact (held_of_ret_call list_of_record (simplify_start starts)
             (simplify_seed starts) (dcode_of CUd.arg_types_by_use_id)
             (dcode_of UCP.continuation_arg_types) UCP.Non_recursive
             (ats ++ lt) u24
             ltac:(in_values values_Unbox_continuation_params)
             ltac:(assumption) Happ). }
  rstep L (k_de_typing_env starts henv1) in H as tenvh u25 R25.
  rstep L (k_find_params starts tenvh pil) in H as ptys uc Rc.
  rstep L
    (k_make_decisions starts (UCP.Non_recursive (ats ++ lt)) henv1 pil ptys)
    in H as pd u26 R26.
  destruct pd as [henv dec]. held_split L. rnorm H.
  rret H.
  rstep L (k_with_denv starts dacc3 henv) in H as dacc4 u27 R27.
  rret H.
  (* [simplify_handler]: at the fuel of [prepare_dacc_for_handlers],
     whose unit is already had. *)
  cbn [LC.simplify_handler] in H. unfold seq in H.
  rstep L (k_typing_env starts dacc4) in H as tenv2 u28 R28.
  rstep L (k_notify starts tenv2 (th_cont (bt_head tr))) in H as un u29 R29.
  destruct un.
  rstep L (k_cue starts dacc4) in H as cue4 u30 R30.
  rstep L (k_reset starts cue4) in H as cuer u31 R31.
  rstep L (k_with_cue starts dacc4 cuer) in H as dacc5 u32 R32.
  rstep L (k_append starts BPd.empty (th_params (bt_head tr))) in H
    as allp u33 R33.
  unfold papp4 in H. rret H.
  rsub in H as dacch u34 R34.
  destruct (Kflow dacc5 (th_cont (bt_head tr)) false false allp n u33 dacch
              u34 ltac:(assumption) ltac:(held_solve L) R34)
    as (Hok34 & Hh34 & Hg34 & Hs34).
  (* The second trace, and the call on the handler. The field of
     the record that this arm does not use is given a value of the
     walk. *)
  exists
    {| ht_prep := pp; ht_join := jr; ht_u19 := u19; ht_tenv := tenv;
       ht_u20 := u20; ht_car := car; ht_u21 := u21; ht_henv0 := henv0;
       ht_u22 := u22; ht_henv := henv; ht_u23 := u23; ht_alc := alc2;
       ht_u24 := u24; ht_dacc3 := dacc3; ht_u25 := u25;
       ht_decisions := dec; ht_u26 := u26; ht_dacc4 := dacc4;
       ht_u27 := u27; ht_tenv2 := tenv2; ht_u28 := u28; ht_u29 := u29;
       ht_cue4 := cue4; ht_u30 := u30; ht_cue_reset := cuer; ht_u31 := u31;
       ht_dacc5 := dacc5; ht_u32 := u32; ht_all_params := allp;
       ht_u33 := u33; ht_dacc_h := dacch; ht_u34 := u34 |}.
  split; [exact Hfrom | ].
  split.
  { unfold kept_demoted_handler_trace_holds. cbv zeta.
    split; [exact Hhs | split; [exact Hhh | split; [exact Hmh | ]]].
    split; [exact Hph | ].
    unfold kept_demoted_end_holds. cbv zeta.
    exists henv1, lt, tenvh, ptys, ud, uc.
    cbn [ht_prep ht_join ht_u19 ht_tenv ht_u20 ht_car ht_u21 ht_henv0 ht_u22
      ht_henv ht_u23 ht_alc ht_u24 ht_dacc3 ht_u25 ht_decisions ht_u26
      ht_dacc4 ht_u27 ht_tenv2 ht_u28 ht_u29 ht_cue4 ht_u30 ht_cue_reset
      ht_u31 ht_dacc5 ht_u32 ht_all_params ht_u33 ht_dacc_h ht_u34 pp md hd
      hp_mid hp_params_incl hp_u18 hm_head hm_dacc2 hm_arg_types hm_use_list
      hh_n].
    repeat split; assumption. }
  split.
  { unfold handler_end_held. cbv zeta.
    cbn [ht_prep ht_u34 ht_dacc_h pp md hd hp_mid hp_u18 hp_env_at_fork
      hp_lifted_epa hm_head hm_use_list hh_s0 hh_consts].
    split; [assumption | split; [stays_chain L | split]];
      [held_solve L | split; [exact Hok18 | held_solve L]]. }
  exact H.
Qed.
