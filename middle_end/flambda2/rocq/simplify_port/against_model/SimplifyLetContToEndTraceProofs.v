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

(* THE PROOF OF THE STATEMENT OF SimplifyLetContToEndTraceSpec.v: the
   third part of the walk of [simplify_let_cont] at a [Let_cont] that
   is not recursive, of the run only.

   THE ORDER. 1. A computation that is out of fuel does not return.
   2. The test of specialization: where
   [specialize_continuation_if_needed] returned and the list of uses
   is not two or more, the test passed in one of its three ways and
   the function that it was given returned the same. 3. The closure
   of lines 1840 to 1918: nine computations, then the call of the
   [down_to_up]. 4. The walk: the text's callback of the handler, the
   closure of lines 2353 to 2398 and
   [after_downwards_traversal_of_body_and_handlers], taken apart
   call by call at the fuel of the run.

   NO FACT OF THE STATES IS USED OR PROVED: every computation is taken
   by the tactic [rsub] of SimplifyLetContToBodyTraceProofs.v, which
   says of a sub-expression that it returned, at the fuel, from the
   state where the one before ended.

   NO TACTIC IS DEFINED HERE. The walk uses the tactics [rsub], [rret]
   and [rnorm] of SimplifyLetContToBodyTraceProofs.v and its lemmas
   of a run.

   This file follows no file of the compiler: it steps through the
   Rocq text of Simplify by the names of that text, and writes out no
   function of it. *)

From Stdlib Require Import ZArith List Bool.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.Simplify_expr SimplifyPort.Simplify_let_cont_expr.
From SimplifyPort.decl Require Continuation Continuation_uses
  Continuation_uses_env Downwards_acc Flambda One_continuation_use
  Simplified_expr Simplify_common.
(* The proofs of the first part (its tactics and its lemmas of a
   run), then the files of the second part and of this one, last. *)
From SimplifyPortAgainstModel Require Import
  SimplifyLetContToBodyTraceSpec SimplifyLetContToBodyTraceProofs
  SimplifyLetContToHandlerTextCopy SimplifyLetContToHandlerTraceSpec
  SimplifyLetContToEndTextCopy SimplifyLetContToEndTraceSpec.
Import ListNotations.

Local Abbreviation DAt := SimplifyPort.decl.Downwards_acc.t.
Local Abbreviation SEt := SimplifyPort.decl.Simplified_expr.t.
Local Abbreviation DTt :=
  LC.after_downwards_traversal_of_body_and_handlers_data.
Local Abbreviation HDt := LC.handler_after_downwards_traversal.
Local Abbreviation CUt := SimplifyPort.decl.Continuation_uses.t.
Local Abbreviation Ut := SimplifyPort.decl.One_continuation_use.t.
Local Abbreviation dtu_type :=
  (SimplifyPort.decl.Simplify_common.down_to_up SEt).

(* ======================================================================== *)
(* 1. Of a run that is out of fuel                                          *)
(* ======================================================================== *)

(* A computation that is out of fuel does not return. *)
Lemma out_of_fuel_does_not_return {A : Type} (n : nat) (s : ocaml_state)
    (r : A) (s' : ocaml_state) :
  run (@out_of_fuel A) n s = Returned r s' -> False.
Proof. intro H. cbv [run out_of_fuel] in H. discriminate H. Qed.

(* ======================================================================== *)
(* 2. The test of specialization                                            *)
(* ======================================================================== *)

(* WHERE [specialize_continuation_if_needed] (1730 to 1806) RETURNED,
   at a fuel that has a unit, and the list that the declared
   [get_uses] answers in it is not two uses or more: the test passed
   in one of its three ways, and the function that it was given, on
   the accumulator and the data that it was given, returned the same
   at that fuel. The two fatal errors of the text do not return
   ([fatal_errorf_args_never_returns], Kit_laws.v). *)
Lemma spec_test_walk (f5 : fuel)
    (se : SimplifyPort.decl.Simplify_common.expr_simplifier
            SimplifyPort.decl.Flambda.Expr.t)
    (dacc : DAt) (data : DTt) (k : DAt -> DTt -> M (SEt * DAt)) (n : nat)
    (v8 : ocaml_state) (r : SEt * DAt) (s' : ocaml_state) :
  (forall (cont : Kd.Map.key) (handler : HDt) (v9 : ocaml_state)
     (set : Kd.Set_.t) (u2 u3 : ocaml_state) (uses : CUt) (u4 : ocaml_state)
     (x : list Ut) (u5 : ocaml_state),
     run (Kd.Map.get_singleton (LC.handlers data)) n v8
     = Returned (Some (cont, handler)) v9 ->
     run (DAd.continuations_to_specialize dacc) n v9 = Returned set u2 ->
     run (Kd.Set_.mem cont set) n u2 = Returned true u3 ->
     run (CUEd.get_continuation_uses (LC.cont_uses_env data) cont) n u3
     = Returned (Some uses) u4 ->
     run (CUd.get_uses uses) n u4 = Returned x u5 ->
     not_two_or_more x) ->
  run (LC.specialize_continuation_if_needed (More f5) se dacc data k) n v8
  = Returned r s' ->
  exists (single : option (Kd.Map.key * HDt)) (v9 v10 : ocaml_state),
    run (Kd.Map.get_singleton (LC.handlers data)) n v8 = Returned single v9
    /\ spec_test_passes (LC.cont_uses_env data) dacc n single v9 v10
    /\ run (k dacc data) n v10 = Returned r s'.
Proof.
  intros Cspec H.
  cbn [LC.specialize_continuation_if_needed] in H.
  rsub in H as single v9 R9.
  destruct single as [[cont handler] | ].
  2: { exists None, v9, v9.
       split; [exact R9 | split; [reflexivity | exact H]]. }
  rnorm H.
  rsub in H as set u2 Ra.
  rsub in H as b u3 Rb.
  destruct b.
  2: { rnorm H. exists (Some (cont, handler)), v9, u3.
       split; [exact R9 | split; [ | exact H]].
       cbn [spec_test_passes]. exists set, u2, false, u3.
       split; [exact Ra | split; [exact Rb | reflexivity]]. }
  rnorm H.
  rsub in H as ouses u4 Rc.
  destruct ouses as [uses | ].
  2: { rnorm H.
       exact (False_ind _ (fatal_errorf_args_never_returns _ _ _ _ _ _ H)). }
  rnorm H.
  rsub in H as ul u5 Rd.
  pose proof (Cspec cont handler v9 set u2 u3 uses u4 ul u5 R9 Ra Rb Rc Rd)
    as Hn.
  destruct ul as [ | use [ | use2 rest]].
  - rnorm H.
    exact (False_ind _ (fatal_errorf_args_never_returns _ _ _ _ _ _ H)).
  - rnorm H. exists (Some (cont, handler)), v9, u5.
    split; [exact R9 | split; [ | exact H]].
    cbn [spec_test_passes]. exists set, u2, true, u3.
    split; [exact Ra | split; [exact Rb | ]].
    exists uses, u4, use. split; [exact Rc | exact Rd].
  - exact (False_ind _ Hn).
Qed.

(* ======================================================================== *)
(* 3. The closure of lines 1840 to 1918                                     *)
(* ======================================================================== *)

(* WHERE THE CLOSURE RETURNED, on an accumulator and data, at a fuel:
   its nine computations returned, each from the state where the one
   before ended, and the call of the [down_to_up] on what the last
   two answered returned the same at that fuel. *)
Lemma end_k_walk (dtu : dtu_type) (dacc : DAt) (data : DTt) (n : nat)
    (v10 : ocaml_state) (r : SEt * DAt) (s' : ocaml_state) :
  run (end_k_text dtu dacc data) n v10 = Returned r s' ->
  exists er : end_rest,
    end_rest_holds data dacc n v10 er
    /\ run (dtu (er_dacc_e er) (er_se_e er)) n (er_u_e er) = Returned r s'.
Proof.
  intro H. unfold end_k_text in H. rnorm H.
  rsub in H as dacc5 v11 R11.
  rsub in H as dacc6 v12 R12.
  rsub in H as cue_out v13 R13.
  rsub in H as dacc7 v14 R14.
  rsub in H as rebuilt v15 R15.
  rsub in H as dacc_e v16 R16.
  rsub in H as groups v17 R17.
  repeat rewrite run_bind_assoc in H.
  rsub in H as invp v18 R18.
  rret H.
  rsub in H as se_e u_e R19.
  exists
    {| er_dacc5 := dacc5; er_v11 := v11; er_dacc6 := dacc6; er_v12 := v12;
       er_cue_out := cue_out; er_v13 := v13; er_dacc7 := dacc7;
       er_v14 := v14; er_rebuilt := rebuilt; er_v15 := v15;
       er_dacc_e := dacc_e; er_v16 := v16; er_groups := groups;
       er_v17 := v17; er_inv_params := invp; er_v18 := v18;
       er_se_e := se_e; er_u_e := u_e |}.
  split; [ | exact H].
  unfold end_rest_holds.
  cbn [er_dacc5 er_v11 er_dacc6 er_v12 er_cue_out er_v13 er_dacc7 er_v14
    er_rebuilt er_v15 er_dacc_e er_v16 er_groups er_v17 er_inv_params
    er_v18 er_se_e er_u_e].
  repeat split; assumption.
Qed.

(* ======================================================================== *)
(* 4. The walk                                                              *)
(* ======================================================================== *)

Theorem to_end_same_run : to_end_same_run_statement.
Proof.
  intros c f1 tr ht n dacc1 se1 s1 r s' Clift Cspec H.
  (* The callback of the handler (2073 to 2085): the flow leaves the
     continuation; the uses; the continuation is not recursive. *)
  unfold trace_handler_callback, handler_cb_text in H. rnorm H.
  unfold papp1 in H. rret H.
  rsub in H as dacc2 v1 R1.
  rsub in H as cue_h v2 R2.
  rret H.
  (* The closure of lines 2353 to 2398. *)
  unfold trace_k, handler_k_text in H. rnorm H.
  rsub in H as p3 v3 R3.
  destruct p3 as [dacc3 consts_h]. rnorm H.
  rsub in H as consts_fork v4 R4.
  rsub in H as cue_far v5 R5.
  rsub in H as dacc4 v6 R6.
  repeat rewrite run_bind_assoc in H.
  rsub in H as handlers v7 R7.
  rret H.
  pose (eh :=
          {| eh_n := n; eh_dacc0 := dacc1; eh_se0 := se1; eh_s0 := s1;
             eh_dacc1 := dacc2; eh_v1 := v1; eh_cue_h := cue_h; eh_v2 := v2;
             eh_dacc2 := dacc3; eh_consts_h := consts_h; eh_v3 := v3;
             eh_consts_fork := consts_fork; eh_v4 := v4;
             eh_cue_far := cue_far; eh_v5 := v5; eh_dacc3 := dacc4;
             eh_v6 := v6; eh_handlers := handlers; eh_v7 := v7 |}).
  assert (Hfrom : end_head_from eh n dacc1 se1 s1).
  { unfold end_head_from. cbn [eh eh_n eh_dacc0 eh_se0 eh_s0].
    repeat split. }
  assert (Hhead : end_head_holds tr ht eh).
  { unfold end_head_holds. cbv zeta.
    cbn [eh eh_n eh_dacc0 eh_se0 eh_s0 eh_dacc1 eh_v1 eh_cue_h eh_v2
      eh_dacc2 eh_consts_h eh_v3 eh_consts_fork eh_v4 eh_cue_far eh_v5
      eh_dacc3 eh_v6 eh_handlers eh_v7].
    repeat split; assumption. }
  (* [after_downwards_traversal_of_body_and_handlers]: its unit of
     fuel is there; the lifted list, which is empty. *)
  cbn [LC.after_downwards_traversal_of_body_and_handlers] in H.
  rsub in H as p8 v8 R8.
  pose proof (Clift eh p8 v8 Hfrom Hhead R8) as Hl.
  destruct p8 as [dacc5 lifted]. cbn [snd] in Hl. subst lifted. rnorm H.
  rret H.
  (* One unit of fuel more: else [down_to_up_for_lifted_continuations]
     is out of fuel, which does not return. At the empty list it
     answers the [down_to_up] that it was given. *)
  revert H. destruct (hp_f4 (ht_prep ht)) as [ | f5] eqn:Ef; intro H.
  { rsub in H as d u Rout.
    cbn [LC.down_to_up_for_lifted_continuations] in Rout.
    exact (False_ind _ (out_of_fuel_does_not_return _ _ _ _ Rout)). }
  cbn [LC.down_to_up_for_lifted_continuations] in H. rret H.
  (* The function that [specialize_continuation_if_needed] is given is
     the closure of lines 1840 to 1918 at the [down_to_up] of the
     outer call, and its data are the data of the head: by
     conversion. *)
  change
    (run
       (LC.specialize_continuation_if_needed (More f5)
          (SimplifyPort.Simplify_expr.simplify_expr f1) dacc5
          (head_data tr ht eh) (end_k_text (en_dtu c)))
       n v8
     = Returned r s')
    in H.
  destruct
    (spec_test_walk f5 (SimplifyPort.Simplify_expr.simplify_expr f1) dacc5
       (head_data tr ht eh) (end_k_text (en_dtu c)) n v8 r s'
       (fun cont handler v9 set u2 u3 uses u4 x u5 Ha Hb Hc Hd He =>
          Cspec eh dacc5 v8 cont handler v9 set u2 u3 uses u4 x u5 Hfrom
            Hhead R8 Ha Hb Hc Hd He)
       H)
    as (single & v9 & v10 & R9 & Htest & Hk).
  destruct (end_k_walk (en_dtu c) dacc5 (head_data tr ht eh) n v10 r s' Hk)
    as (er & Hrest & Hcall).
  (* The third trace, and the call of the [down_to_up]. *)
  exists
    {| et_mid :=
         {| em_head := eh; em_dacc4 := dacc5; em_v8 := v8; em_f5 := f5;
            em_single := single; em_v9 := v9; em_v10 := v10 |};
       et_rest := er |}.
  split; [exact Hfrom | split; [ | exact Hcall]].
  unfold end_trace_holds. cbv zeta.
  cbn [et_mid et_rest em_head em_dacc4 em_v8 em_f5 em_single em_v9 em_v10].
  split; [exact Hhead | split; [ | exact Hrest]].
  unfold end_mid_holds. cbv zeta.
  cbn [em_head em_dacc4 em_v8 em_f5 em_single em_v9 em_v10].
  split; [exact R8 | split; [exact Ef | split; [exact R9 | exact Htest]]].
Qed.
