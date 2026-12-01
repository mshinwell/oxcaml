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

(* CR mshinwell: ONE STEP OF THE PROOF BELOW (a [replace]) WRITES OUT
   ONE ARGUMENT OF A CALL OF Simplify_let_cont_expr.v (the option of
   its line 2348, in [simplify_handlers]: the continuation, if the
   handler is an exception handler), to say that it is [None] where
   the handler is not one. That file follows
   middle_end/flambda2/simplify/simplify_let_cont_expr.ml (Git blob
   1e6776fc47b1065bac6f7441cda8d138509731a2), a file under the
   compiler's licence (LGPL-2.1 with the special exception on linking,
   the file LICENSE at the root of this repository). The head above
   is the MIT head of this folder. Which notice should this file
   carry: the donor's head, this one, or both with separately scoped
   notices? *)

(* THE PROOF OF THE STATEMENT OF SimplifyLetContToHandlerTraceSpec.v:
   the second part of the walk of [simplify_let_cont] at a [Let_cont]
   that is not recursive.

   THE ORDER. 1. Of a run that is out of fuel. 2. Each declared call
   of the path that is in the list of record keeps the states of
   record; the constants held. 3. The three sub-expressions taken
   whole keep (the test of the toplevel, the mark of a cold handler,
   and [extra_params_and_args_for_lifting] under the assumed keeping
   of its fold). 4. The walk: the text of
   [after_downwards_traversal_of_body], [simplify_handlers],
   [prepare_dacc_for_handlers] and [simplify_handler], taken apart
   call by call at the fuel of the run.

   THE LAST STEP OF THE WALK is [exact]: there Rocq compares, by
   conversion, the call of the text that the walk has come to with
   the call of the statement, whose callback is made of the closures
   written out in SimplifyLetContToHandlerTextCopy.v.

   NO TACTIC IS DEFINED HERE. The walk uses the tactics [rstep],
   [rret], [rsub] and [rnorm] of SimplifyLetContToBodyTraceProofs.v.

   This file follows no file of the compiler: it steps through the
   Rocq text of Simplify by the names of that text, and writes out no
   function of it; the CR above is for the one argument that it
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
  SimplifyLetContToHandlerTraceSpec.
Import ListNotations.

Module Fd := SimplifyPort.decl.Flambda.
Module RHd := SimplifyPort.decl.Replay_history.
Module SEd := SimplifyPort.decl.Simplified_expr.

(* ======================================================================== *)
(* 1. Of a run that is out of fuel                                          *)
(* ======================================================================== *)

(* A computation that is out of fuel does not return. *)
Lemma run_out_inv {A : Type} (n : nat) (s : ocaml_state) (r : A)
    (s' : ocaml_state) :
  run (@out_of_fuel A) n s = Returned r s' -> False.
Proof. intro H. cbv [run out_of_fuel] in H. discriminate H. Qed.

(* ======================================================================== *)
(* 2. The calls of the path keep the states of record                       *)
(* ======================================================================== *)

Lemma k_are_lifting (starts : run_start -> Prop) (dacc : DAd.t) :
  call_keeps (record_states starts) dacc (DAd.are_lifting_conts dacc).
Proof.
  keeps_by (mk_call _ _ (fun p => DAd.are_lifting_conts p)) dacc
    using (in_list calls_Downwards_acc).
Qed.

Lemma k_get_cont_uses (starts : run_start -> Prop) (cue : CUEd.t)
    (cont : Kd.t) :
  call_keeps (record_states starts) (cue, cont)
    (CUEd.get_continuation_uses cue cont).
Proof.
  keeps_by (mk_call _ _ (fun p => CUEd.get_continuation_uses (F p) (S p)))
    (cue, cont)
    using (in_list calls_Continuation_uses_env).
Qed.

Lemma k_think (starts : run_start -> Prop) (ie : bool) (cont : Kd.t)
    (uses : CUd.t) :
  call_keeps (record_states starts) (ie, cont, uses)
    (ALC.think_about_lifting_out_of ie cont uses).
Proof.
  keeps_by
    (mk_call _ _
       (fun p => ALC.think_about_lifting_out_of (F (F p)) (S (F p)) (S p)))
    (ie, cont, uses)
    using (in_list calls_Are_lifting_conts).
Qed.

Lemma k_with_alc (starts : run_start -> Prop) (dacc : DAd.t) (x : ALC.t) :
  call_keeps (record_states starts) (dacc, x)
    (DAd.with_are_lifting_conts dacc x).
Proof.
  keeps_by (mk_call _ _ (fun p => DAd.with_are_lifting_conts (F p) (S p)))
    (dacc, x)
    using (in_list calls_Downwards_acc).
Qed.

Lemma k_at_unit (starts : run_start -> Prop) (denv : DEd.t) :
  call_keeps (record_states starts) denv (DEd.at_unit_toplevel denv).
Proof.
  keeps_by (mk_call _ _ (fun p => DEd.at_unit_toplevel p)) denv
    using (in_list calls_Downwards_env).
Qed.

Lemma k_unit_exn (starts : run_start -> Prop) (denv : DEd.t) :
  call_keeps (record_states starts) denv
    (DEd.unit_toplevel_exn_continuation denv).
Proof.
  keeps_by (mk_call _ _ (fun p => DEd.unit_toplevel_exn_continuation p)) denv
    using (in_list calls_Downwards_env).
Qed.

Lemma k_of_list (starts : run_start -> Prop) (l : list Kd.t) :
  call_keeps (record_states starts) l (Kd.Set_.of_list l).
Proof.
  keeps_by (mk_call _ _ (fun p => Kd.Set_.of_list p)) l
    using (in_list calls_Continuation).
Qed.

Lemma k_all_used (starts : run_start -> Prop) (cue : CUEd.t) :
  call_keeps (record_states starts) cue (CUEd.all_continuations_used cue).
Proof.
  keeps_by (mk_call _ _ (fun p => CUEd.all_continuations_used p)) cue
    using (in_list calls_Continuation_uses_env).
Qed.

Lemma k_subset (starts : run_start -> Prop) (a b : Kd.Set_.t) :
  call_keeps (record_states starts) (a, b) (Kd.Set_.subset a b).
Proof.
  keeps_by (mk_call _ _ (fun p => Kd.Set_.subset (F p) (S p))) (a, b)
    using (in_list calls_Continuation).
Qed.

Lemma k_set_toplevel (starts : run_start -> Prop) (denv : DEd.t) (b : bool) :
  call_keeps (record_states starts) (denv, b)
    (DEd.set_at_unit_toplevel_state denv b).
Proof.
  keeps_by (mk_call _ _ (fun p => DEd.set_at_unit_toplevel_state (F p) (S p)))
    (denv, b)
    using (in_list calls_Downwards_env).
Qed.

Lemma k_mark_cold (starts : run_start -> Prop) (denv : DEd.t) :
  call_keeps (record_states starts) denv (DEd.mark_as_cold denv).
Proof.
  keeps_by (mk_call _ _ (fun p => DEd.mark_as_cold p)) denv
    using (in_list calls_Downwards_env).
Qed.

Lemma k_de_is_cold (starts : run_start -> Prop) (denv : DEd.t) :
  call_keeps (record_states starts) denv (DEd.is_cold denv).
Proof.
  keeps_by (mk_call _ _ (fun p => DEd.is_cold p)) denv
    using (in_list calls_Downwards_env).
Qed.

Lemma k_arg_types (starts : run_start -> Prop) (uses : CUd.t) :
  call_keeps (record_states starts) uses (CUd.get_arg_types_by_use_id uses).
Proof.
  keeps_by (mk_call _ _ (fun p => CUd.get_arg_types_by_use_id p)) uses
    using (in_list calls_Continuation_uses).
Qed.

Lemma k_get_uses (starts : run_start -> Prop) (uses : CUd.t) :
  call_keeps (record_states starts) uses (CUd.get_uses uses).
Proof.
  keeps_by (mk_call _ _ (fun p => CUd.get_uses p)) uses
    using (in_list calls_Continuation_uses).
Qed.

Lemma k_sort (starts : run_start -> Prop) (cont : Kd.t) :
  call_keeps (record_states starts) cont (Kd.sort cont).
Proof.
  keeps_by (mk_call _ _ (fun p => Kd.sort p)) cont
    using (in_list calls_Continuation).
Qed.

Lemma k_enter_handler (starts : run_start -> Prop) (lp : LCPd.t)
    (denv : DEd.t) :
  call_keeps (record_states starts) (lp, denv)
    (DEd.enter_continuation_handler lp denv).
Proof.
  keeps_by (mk_call _ _ (fun p => DEd.enter_continuation_handler (F p) (S p)))
    (lp, denv)
    using (in_list calls_Downwards_env).
Qed.

Lemma k_lcp_bound (starts : run_start -> Prop) (lp : LCPd.t) :
  call_keeps (record_states starts) lp (LCPd.bound_parameters lp).
Proof.
  keeps_by (mk_call _ _ (fun p => LCPd.bound_parameters p)) lp
    using (in_list calls_Lifted_cont_params).
Qed.

Lemma k_init_epa (starts : run_start -> Prop) (params : BPd.t) :
  call_keeps (record_states starts) params
    (EPAd.init_with_params_only params).
Proof.
  keeps_by (mk_call _ _ (fun p => EPAd.init_with_params_only p)) params
    using (in_list calls_Continuation_extra_params_and_args).
Qed.

Lemma k_append (starts : run_start -> Prop) (a b : BPd.t) :
  call_keeps (record_states starts) (a, b) (BPd.append a b).
Proof.
  keeps_by (mk_call _ _ (fun p => BPd.append (F p) (S p))) (a, b)
    using (in_list calls_Bound_parameters).
Qed.

(* The declared call of the join, at the two [None] and the [false]
   that the text gives it on this path. *)
Lemma k_join (starts : run_start -> Prop) (uses : list OCU.t) (env : DEd.t)
    (consts : LCSd.t) (params : BPd.t) (epa : EPAd.t) :
  call_keeps (record_states starts)
    (@None (RHd.t * bool), @None SimplifyPort.decl.Scope.t, uses, false, env,
     consts, params, epa)
    (JPd.compute_handler_env None None uses false env consts params epa).
Proof.
  keeps_by
    (mk_call _ _
       (fun p =>
          JPd.compute_handler_env (F (F (F (F (F (F (F p)))))))
            (S (F (F (F (F (F (F p))))))) (S (F (F (F (F (F p))))))
            (S (F (F (F (F p))))) (S (F (F (F p)))) (S (F (F p))) (S (F p))
            (S p)))
    (@None (RHd.t * bool), @None SimplifyPort.decl.Scope.t, uses, false, env,
     consts, params, epa)
    using (in_list calls_Join_points).
Qed.

Lemma k_typing_env (starts : run_start -> Prop) (dacc : DAd.t) :
  call_keeps (record_states starts) dacc (DAd.typing_env dacc).
Proof.
  keeps_by (mk_call _ _ (fun p => DAd.typing_env p)) dacc
    using (in_list calls_Downwards_acc).
Qed.

Lemma k_car (starts : run_start -> Prop) (tenv : TEd.t) :
  call_keeps (record_states starts) tenv (TEd.code_age_relation tenv).
Proof.
  keeps_by (mk_call _ _ (fun p => TEd.code_age_relation p)) tenv
    using (in_list calls_Flambda2_types).
Qed.

Lemma k_with_car (starts : run_start -> Prop)
    (car : SimplifyPort.decl.Flambda2_types.Code_age_relation.t)
    (denv : DEd.t) :
  call_keeps (record_states starts) (car, denv)
    (DEd.with_code_age_relation car denv).
Proof.
  keeps_by (mk_call _ _ (fun p => DEd.with_code_age_relation (F p) (S p)))
    (car, denv)
    using (in_list calls_Downwards_env).
Qed.

Lemma k_bump (starts : run_start -> Prop) (denv : DEd.t) :
  call_keeps (record_states starts) denv (DEd.bump_current_level_scope denv).
Proof.
  keeps_by (mk_call _ _ (fun p => DEd.bump_current_level_scope p)) denv
    using (in_list calls_Downwards_env).
Qed.

Lemma k_no_lifting (starts : run_start -> Prop) (x : ALC.reason) :
  call_keeps (record_states starts) x (ALC.no_lifting x).
Proof.
  keeps_by (mk_call _ _ (fun p => ALC.no_lifting p)) x
    using (in_list calls_Are_lifting_conts).
Qed.

Lemma k_do_not_unbox (starts : run_start -> Prop) (params : BPd.t) :
  call_keeps (record_states starts) params
    (UCP.make_do_not_unbox_decisions params).
Proof.
  keeps_by (mk_call _ _ (fun p => UCP.make_do_not_unbox_decisions p)) params
    using (in_list calls_Unbox_continuation_params).
Qed.

Lemma k_notify (starts : run_start -> Prop) (tenv : TEd.t) (cont : Kd.t) :
  call_keeps (record_states starts) (tenv, cont)
    (TEd.notify_test_observer tenv cont).
Proof.
  keeps_by (mk_call _ _ (fun p => TEd.notify_test_observer (F p) (S p)))
    (tenv, cont)
    using (in_list calls_Flambda2_types).
Qed.

Lemma k_reset (starts : run_start -> Prop) (cue : CUEd.t) :
  call_keeps (record_states starts) cue (CUEd.reset_uses cue).
Proof.
  keeps_by (mk_call _ _ (fun p => CUEd.reset_uses p)) cue
    using (in_list calls_Continuation_uses_env).
Qed.

(* Two declared constants are held at every state with [ok]. *)
Lemma k_bp_empty_held (starts : run_start -> Prop) (s : ocaml_state) :
  ok (record_states starts) s -> held (record_states starts) s BPd.empty.
Proof.
  intro Hok.
  exact
    (held_of_constant list_of_record (simplify_start starts)
       (simplify_seed starts) (dcode_of BPd.t) BPd.empty s
       ltac:(in_values values_Bound_parameters) Hok).
Qed.

Lemma k_inlinable_held (starts : run_start -> Prop) (s : ocaml_state) :
  ok (record_states starts) s ->
  held (record_states starts) s ALC.In_inlinable_continuation.
Proof.
  intro Hok.
  exact
    (held_of_constant list_of_record (simplify_start starts)
       (simplify_seed starts) (dcode_of ALC.reason)
       ALC.In_inlinable_continuation s
       ltac:(in_values values_Are_lifting_conts) Hok).
Qed.

(* ======================================================================== *)
(* 3. The three sub-expressions taken whole keep                            *)
(* ======================================================================== *)

Lemma at_unit_toplevel_text_kept (starts : run_start -> Prop) (denv : DEd.t)
    (ie : bool) (cont : Kd.t) (cue : CUEd.t) (n : nat) (s : ocaml_state)
    (b : bool) (s' : ocaml_state) :
  ok (record_states starts) s -> held (record_states starts) s denv ->
  held (record_states starts) s cont -> held (record_states starts) s cue ->
  run (at_unit_toplevel_text denv ie cont cue) n s = Returned b s' ->
  ok (record_states starts) s' /\ grows (record_states starts) s s' /\
  stays (record_states starts) s s'.
Proof.
  intros Hok Hd Hc Hu H.
  pose proof (reached_stays_laws list_of_record (simplify_start starts)
                (simplify_seed starts)) as L.
  unfold at_unit_toplevel_text in H.
  rstep L (k_at_unit starts denv) in H as tmp1 s1 R1.
  destruct tmp1; cbv [and_then] in H.
  - destruct ie; cbn [negb] in H; rnorm H.
    + destruct (run_ret_inv _ _ _ _ _ H) as [_ <-].
      split; [assumption | split; [grows_chain | stays_chain L]].
    + rstep L (k_unit_exn starts denv) in H as tmp2 s2 R2.
      rstep L (k_of_list starts [cont; tmp2]) in H as tmp3 s3 R3.
      rstep L (k_all_used starts cue) in H as tmp4 s4 R4.
      destruct (run_keeps (record_states starts) _ _ _ _ _ _ H
                  (k_subset starts tmp4 tmp3) ltac:(assumption)
                  ltac:(held_solve L))
        as (Hok5 & _ & Hg5 & Hs5).
      split; [assumption | split; [grows_chain | stays_chain L]].
  - destruct (run_ret_inv _ _ _ _ _ H) as [_ <-].
    split; [assumption | split; [grows_chain | stays_chain L]].
Qed.

Lemma mark_cold_text_kept (starts : run_start -> Prop) (ic : bool)
    (denv : DEd.t) (n : nat) (s : ocaml_state) (d : DEd.t)
    (s' : ocaml_state) :
  ok (record_states starts) s -> held (record_states starts) s denv ->
  run (mark_cold_text ic denv) n s = Returned d s' ->
  ok (record_states starts) s' /\ held (record_states starts) s' d /\
  grows (record_states starts) s s' /\ stays (record_states starts) s s'.
Proof.
  intros Hok Hd H.
  pose proof (reached_stays_laws list_of_record (simplify_start starts)
                (simplify_seed starts)) as L.
  destruct ic; unfold mark_cold_text in H.
  - exact (run_keeps (record_states starts) denv _ n s d s' H
             (k_mark_cold starts denv) Hok Hd).
  - destruct (run_ret_inv _ _ _ _ _ H) as [<- <-].
    split; [assumption | split; [assumption | split]];
      [ exact (grows_refl (record_states starts) s)
      | exact (stays_refl (record_states starts) L s) ].
Qed.

(* [extra_params_and_args_for_lifting] (342 to 364): two declared
   calls, then the fold, whose keeping is assumed. *)
Lemma lifting_text_kept (starts : run_start -> Prop) (lp : LCPd.t)
    (uses : list OCU.t) (n : nat) (s : ocaml_state) (e : EPAd.t)
    (s' : ocaml_state) :
  lifting_fold_keeps (record_states starts) ->
  ok (record_states starts) s -> held (record_states starts) s lp ->
  held (record_states starts) s uses ->
  run (LC.extra_params_and_args_for_lifting lp uses) n s = Returned e s' ->
  ok (record_states starts) s' /\ held (record_states starts) s' e /\
  grows (record_states starts) s s' /\ stays (record_states starts) s s'.
Proof.
  intros Kfold Hok Hl Hu H.
  pose proof (reached_stays_laws list_of_record (simplify_start starts)
                (simplify_seed starts)) as L.
  unfold LC.extra_params_and_args_for_lifting in H.
  rstep L (k_lcp_bound starts lp) in H as tmp1 s1 R1.
  rstep L (k_init_epa starts tmp1) in H as epa s2 R2.
  destruct (Kfold lp epa uses n s2 e s' ltac:(assumption) ltac:(held_solve L)
              H)
    as (Hok3 & Hh3 & Hg3 & Hs3).
  split; [assumption | split; [assumption | split]];
    [grows_chain | stays_chain L].
Qed.

(* ======================================================================== *)
(* 4. The walk                                                              *)
(* ======================================================================== *)

Theorem to_handler_same_run : to_handler_same_run_statement.
Proof.
  intros starts c f1 tr n dacc0 se0 s0 r s' St Htr Hend C1 C2 Kflow Kfold Cnl
    Cuses Csort Csingle Hok0 Hst0 Hheld0 H.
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
  (* Three declared constants. *)
  assert (Hemp : held St s0 LCPd.empty)
    by (apply (k_empty_held starts); assumption).
  assert (Hbpe : held St s0 BPd.empty)
    by (apply (k_bp_empty_held starts); assumption).
  assert (Hinl : held St s0 ALC.In_inlinable_continuation)
    by (apply (k_inlinable_held starts); assumption).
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
  (* The join: its answer says "a single inlinable use". *)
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
  rstep L (k_bump starts henv0) in H as henv u23 R23.
  rewrite Esi in H. rnorm H.
  (* THE HANDLER IS NOT AN EXCEPTION HANDLER: else the run is through
     the fatal error of the text, which does not return. *)
  assert (Eexn : th_is_exn (bt_head tr) = false).
  { destruct (th_is_exn (bt_head tr)) eqn:E; [exfalso | reflexivity].
    rnorm H.
    repeat rewrite run_bind_assoc in H.
    destruct (run_bind_inv _ _ _ _ _ _ H) as (a & sa & X & _).
    exact (fatal_errorf_args_never_returns _ _ _ _ _ _ X). }
  replace
    (if th_is_exn (bt_head tr) then Some (th_cont (bt_head tr)) else None)
    with (@None Kd.t) in H
    by (rewrite Eexn; reflexivity).
  rnorm H.
  rstep L (k_no_lifting starts ALC.In_inlinable_continuation) in H
    as alc3 u24 R24.
  rstep L (k_with_alc starts dacc2 alc3) in H as dacc3 u25 R25.
  rstep L (k_do_not_unbox starts pil) in H as dec u26 R26.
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
  (* The second trace, and the call on the handler. *)
  exists
    {| ht_prep := pp; ht_join := jr; ht_u19 := u19; ht_tenv := tenv;
       ht_u20 := u20; ht_car := car; ht_u21 := u21; ht_henv0 := henv0;
       ht_u22 := u22; ht_henv := henv; ht_u23 := u23; ht_alc := alc3;
       ht_u24 := u24; ht_dacc3 := dacc3; ht_u25 := u25;
       ht_decisions := dec; ht_u26 := u26; ht_dacc4 := dacc4;
       ht_u27 := u27; ht_tenv2 := tenv2; ht_u28 := u28; ht_u29 := u29;
       ht_cue4 := cue4; ht_u30 := u30; ht_cue_reset := cuer; ht_u31 := u31;
       ht_dacc5 := dacc5; ht_u32 := u32; ht_all_params := allp;
       ht_u33 := u33; ht_dacc_h := dacch; ht_u34 := u34 |}.
  split; [exact Hfrom | ].
  split.
  { unfold handler_trace_holds. cbv zeta.
    split; [exact Hhs | split; [exact Hhh | split; [exact Hmh | ]]].
    split; [exact Hph | ].
    unfold end_holds. cbv zeta.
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
      [held_solve L | split; [exact Hok18 | exact Hh18]]. }
  split; [exact Eexn | ].
  exact H.
Qed.
