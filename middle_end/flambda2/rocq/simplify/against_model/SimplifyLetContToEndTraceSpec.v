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

(* CR mshinwell: the three records of the third trace and the
   definitions over them ([end_head], [end_mid], [end_rest];
   [end_head_holds], [spec_test_passes], [end_mid_holds],
   [end_rest_holds]) say calls of the bodies of [simplify_handler],
   [simplify_handlers], [after_downwards_traversal_of_body_and_handlers]
   and [specialize_continuation_if_needed] of
   Simplify_let_cont_expr.v (which begin at its lines 2049, 2257, 1809
   and 1730) in the order of that text, each applied to fields of the
   records; three sub-expressions of that text and two records that
   the text makes are written out (sections 1 and 2). That file
   follows
   middle_end/flambda2/simplify/simplify_let_cont_expr.ml (Git blob
   1e6776fc47b1065bac6f7441cda8d138509731a2), a file under the
   compiler's licence (LGPL-2.1 with the special exception on linking,
   the file LICENSE at the root of this repository). The head above
   is the MIT head of this folder. Which notice should this file
   carry: the donor's head, this one, or both with separately scoped
   notices? *)

(* The theorem here, proved in SimplifyLetContToEndTraceProofs.v, follows
   the third part of the way down of a [Let_cont] that is not recursive, in
   the Rocq text of Simplify. The part starts at the callback that the
   handler's call is given in a second trace
   (SimplifyLetContToHandlerTraceSpec.v), [trace_handler_callback], and ends
   at the call of [down_to_up] (line 1918) given to the outer call, the call
   of Simplify on the [Let_cont] ([lc_call]). README.md explains the terms
   Rocq text of Simplify, the way down and fuel. The line numbers are those
   of Simplify_let_cont_expr.v.

   A trace records what the computations of one path of the text answer and
   the state where each ends; each computation returns at one fuel from the
   state where the one before ended. [to_end_same_run_statement] says: if the
   callback returns at a fuel, there is a third trace of that run, and the
   call of [down_to_up] on the accumulator and the expression that the trace
   ends with returns, at that fuel, the same answer at the same state.

   The theorem assumes two conditions on the run, [no_lifted_at] and
   [not_specializing_at]: the list of lifted continuations is empty, and the
   test of specialization does not find two uses or more.

   The third trace has three parts: [end_head], seven computations;
   [end_mid], the lifted continuations and the test of specialization; and
   [end_rest], the nine computations of [end_k_text], the closure of lines
   1840 to 1918 (SimplifyLetContToEndTextCopy.v). *)

From Stdlib Require Import ZArith List.
From Simplify Require Import Port_monad Kit_laws.
Require Simplify.Simplify_expr Simplify.Simplify_let_cont_expr.
From Simplify.decl Require Bound_parameters Continuation
  Continuation_extra_params_and_args Continuation_uses
  Continuation_uses_env Downwards_acc Downwards_env Flow Join_points
  Lifted_constant_state Lifted_cont_params One_continuation_use
  Original_handlers Simplified_expr Simplify_common.
(* The first trace; the closures and the second trace; the closure
   written out for the third. *)
From SimplifyAgainstModel Require Import
  SimplifyLetContToBodyTraceSpec SimplifyLetContToHandlerTextCopy
  SimplifyLetContToHandlerTraceSpec SimplifyLetContToEndTextCopy.
Import ListNotations.

Module SEd := Simplify.decl.Simplified_expr.

Local Abbreviation DAt := Simplify.decl.Downwards_acc.t.
Local Abbreviation DEt := Simplify.decl.Downwards_env.t.
Local Abbreviation SEt := Simplify.decl.Simplified_expr.t.
Local Abbreviation Kc := Simplify.decl.Continuation.t.
Local Abbreviation BPs := Simplify.decl.Bound_parameters.t.
Local Abbreviation LCSt := Simplify.decl.Lifted_constant_state.t.
Local Abbreviation CUEt := Simplify.decl.Continuation_uses_env.t.
Local Abbreviation CUt := Simplify.decl.Continuation_uses.t.
Local Abbreviation Ut := Simplify.decl.One_continuation_use.t.
Local Abbreviation FAt := Simplify.decl.Flow.Acc.t.
Local Abbreviation OHt := Simplify.decl.Original_handlers.t.
(* The text's records of a handler after the way down and of the data. *)
Local Abbreviation HDt := LC.handler_after_downwards_traversal.
Local Abbreviation DTt :=
  LC.after_downwards_traversal_of_body_and_handlers_data.
(* The declared types of a simplified handler and of a group of them. *)
Local Abbreviation SHt := Simplify.decl.Simplified_expr.simplified_handler_.
Local Abbreviation SGt :=
  Simplify.decl.Simplified_expr.simplified_handlers_group.

(* ======================================================================== *)
(* 1. Three short sub-expressions of the text, typed here                   *)
(* ======================================================================== *)

(* [end_k_text], the closure of lines 1840 to 1918, is written out by a
   generator in SimplifyLetContToEndTextCopy.v. The three below are typed by
   hand. Where the proof uses them, Rocq checks by conversion that they are
   the sub-expressions of the text. *)

(* The accumulator after the continuation is exited, as the callback of
   the handler's call computes it (2076, 2077). *)
Definition exit_flow_text (dacc : DAt) (cont : Kc) : M DAt :=
  DAd.map_flow_acc dacc (FAd.exit_continuation cont).

(* The environment of uses without the continuations that the handlers
   bind (1873 to 1877). *)
Definition remove_bound_text (handlers : Kd.Map.t HDt) (cue : CUEt)
    : M CUEt :=
  Kd.Map.fold (fun cont _ cont_uses_env => CUEd.remove cont_uses_env cont)
    handlers cue.

(* The function that the text gives [DA.map_flow_acc] (1885 to 1900): it
   adds the extra parameters and arguments of each handler to the
   accumulator of the flow. *)
Definition epa_flow_text (handlers : Kd.Map.t SHt) : FAt -> M FAt :=
  fun flow_acc =>
    Kd.Map.fold
      (fun cont (handler : SHt) flow_acc =>
         SEd.match_simplified_handler_ handler
           (fun _ _ _ _ extra_params_and_args
                invariant_extra_params_and_args _ =>
              let! tmp1 :=
                EPAd.concat extra_params_and_args
                  invariant_extra_params_and_args
              in
              FAd.add_extra_params_and_args cont tmp1 flow_acc))
      handlers flow_acc.

(* ======================================================================== *)
(* 2. The third trace                                                       *)
(* ======================================================================== *)

(* The record of the handler that the text makes (2364 to 2373), at the
   values of the two traces and the simplified handler that the callback is
   called on. *)
Definition end_rebuild (tr : body_trace) (ht : handler_trace) (se1 : SEt)
    : HDt :=
  let h1 := bt_head tr in
  {| LC.original := LC.Non_rec (handler_original h1);
     LC.params := th_params h1;
     LC.simplified_handler := se1;
     LC.is_exn_handler := false;
     LC.is_cold := hm_cold (hp_mid (ht_prep ht));
     LC.continuations_used := Kd.Set_.empty;
     LC.unbox_decisions := ht_decisions ht;
     LC.extra_params_and_args := JPd.extra_params_and_args (ht_join ht) |}.

(* The record of the data that the text makes (2383 to 2395), at the
   values of the two traces and three answers of the head. *)
Definition end_data (tr : body_trace) (ht : handler_trace)
    (consts_fork : LCSt) (cue_far : CUEt) (handlers : Kd.Map.t HDt) : DTt :=
  let md := hp_mid (ht_prep ht) in
  let hd := hm_head md in
  {| LC.after_downwards_traversal_of_body_ := trace_data tr;
     LC.cont_uses_env_after_body := hh_cue hd;
     LC.dacc_after_body := hh_dacc1 hd;
     LC.simplified_body := hh_se0 hd;
     LC.cont_uses_env := cue_far;
     LC.at_unit_toplevel := hm_toplevel md;
     LC.consts_lifted_during_body := hh_consts hd;
     LC.consts_lifted_after_fork := consts_fork;
     LC.lifted_params := LCPd.empty;
     LC.invariant_params := BPd.empty;
     LC.invariant_extra_params_and_args := EPAd.empty;
     LC.handlers := handlers |}.

(* The first part of a third trace, the head: the fuel; the accumulator,
   simplified handler and state that the callback is called on; then what
   the first seven computations answer and the state where each ends. *)
Record end_head : Type := {
  eh_n : nat;
  eh_dacc0 : DAt;
  eh_se0 : SEt;
  eh_s0 : ocaml_state;
  (* the callback, 2073 to 2085 *)
  eh_dacc1 : DAt;
  eh_v1 : ocaml_state;
  eh_cue_h : CUEt;
  eh_v2 : ocaml_state;
  (* the closure 2353 to 2398 *)
  eh_dacc2 : DAt;
  eh_consts_h : LCSt;
  eh_v3 : ocaml_state;
  eh_consts_fork : LCSt;
  eh_v4 : ocaml_state;
  eh_cue_far : CUEt;
  eh_v5 : ocaml_state;
  eh_dacc3 : DAt;
  eh_v6 : ocaml_state;
  eh_handlers : Kd.Map.t HDt;
  eh_v7 : ocaml_state
}.

(* The middle: the accumulator after the lifted continuations are taken,
   and the state there; the fuel in [hp_f4] after one unit; what [get_singleton]
   answers, and the state there; the state where the test of specialization
   ends. *)
Record end_mid : Type := {
  em_head : end_head;
  em_dacc4 : DAt;
  em_v8 : ocaml_state;
  em_f5 : fuel;
  em_single : option (Kd.Map.key * HDt);
  em_v9 : ocaml_state;
  em_v10 : ocaml_state
}.

(* The rest: what the nine computations of [end_k_text] answer and where
   each ends. [down_to_up] is called on [er_dacc_e] and [er_se_e], at the
   last state. *)
Record end_rest : Type := {
  er_dacc5 : DAt;
  er_v11 : ocaml_state;
  er_dacc6 : DAt;
  er_v12 : ocaml_state;
  er_cue_out : CUEt;
  er_v13 : ocaml_state;
  er_dacc7 : DAt;
  er_v14 : ocaml_state;
  er_rebuilt : Kd.Map.t SHt;
  er_v15 : ocaml_state;
  er_dacc_e : DAt;
  er_v16 : ocaml_state;
  er_groups : list SGt;
  er_v17 : ocaml_state;
  er_inv_params : BPs;
  er_v18 : ocaml_state;
  er_se_e : SEt;
  er_u_e : ocaml_state
}.

(* A whole third trace. *)
Record end_trace : Type := {
  et_mid : end_mid;
  et_rest : end_rest
}.

(* A list that does not have two elements or more. *)
Definition not_two_or_more {A : Type} (l : list A) : Prop :=
  match l with
  | _ :: _ :: _ => False
  | _ => True
  end.

(* The head starts at the fuel [n], on [dacc1] and [se1], from the
   state [s1]. *)
Definition end_head_from (eh : end_head) (n : nat) (dacc1 : DAt) (se1 : SEt)
    (s1 : ocaml_state) : Prop :=
  eh_n eh = n /\ eh_dacc0 eh = dacc1 /\ eh_se0 eh = se1 /\ eh_s0 eh = s1.

(* The data of a head. *)
Definition head_data (tr : body_trace) (ht : handler_trace) (eh : end_head)
    : DTt :=
  end_data tr ht (eh_consts_fork eh) (eh_cue_far eh) (eh_handlers eh).

(* The seven computations of the head, each run at the fuel of the head
   from the state where the one before ended. *)
Definition end_head_holds (tr : body_trace) (ht : handler_trace)
    (eh : end_head) : Prop :=
  let h1 := bt_head tr in
  let hd := hm_head (hp_mid (ht_prep ht)) in
  let n := eh_n eh in
  (* 2076, 2077 *)
  run (exit_flow_text (eh_dacc0 eh) (th_cont h1)) n (eh_s0 eh)
  = Returned (eh_dacc1 eh) (eh_v1 eh)
  (* 2079 *)
  /\ run (DAd.continuation_uses_env (eh_dacc1 eh)) n (eh_v1 eh)
     = Returned (eh_cue_h eh) (eh_v2 eh)
  (* 2354 to 2356 *)
  /\ run (DAd.get_and_clear_lifted_constants (eh_dacc1 eh)) n (eh_v2 eh)
     = Returned (eh_dacc2 eh, eh_consts_h eh) (eh_v3 eh)
  (* 2357 to 2359 *)
  /\ run (LCSd.union (hh_consts hd) (eh_consts_h eh)) n (eh_v3 eh)
     = Returned (eh_consts_fork eh) (eh_v4 eh)
  (* 2360 to 2362 *)
  /\ run (CUEd.union (hh_cue hd) (eh_cue_h eh)) n (eh_v4 eh)
     = Returned (eh_cue_far eh) (eh_v5 eh)
  (* 2375 to 2377 *)
  /\ run (DAd.with_are_lifting_conts (eh_dacc2 eh) (hh_previous hd)) n
       (eh_v5 eh)
     = Returned (eh_dacc3 eh) (eh_v6 eh)
  (* 2381 *)
  /\ run (Kd.Map.singleton (th_cont h1) (end_rebuild tr ht (eh_se0 eh))) n
       (eh_v6 eh)
     = Returned (eh_handlers eh) (eh_v7 eh).

(* The test of specialization passes (1738 to 1805), from the state [v9]
   where [get_singleton] answered [single] to [v10]: [single] is [None]; or
   [Kd.Set_.mem] answers [false]; or it answers [true] and [get_uses]
   answers one use. *)
Definition spec_test_passes (cue : CUEt) (dacc : DAt) (n : nat)
    (single : option (Kd.Map.key * HDt)) (v9 v10 : ocaml_state) : Prop :=
  match single with
  | None => v10 = v9
  | Some (cont, _) =>
    exists (set : Kd.Set_.t) (u2 : ocaml_state) (b : bool)
      (u3 : ocaml_state),
      run (DAd.continuations_to_specialize dacc) n v9 = Returned set u2
      /\ run (Kd.Set_.mem cont set) n u2 = Returned b u3
      /\ (if b
          then
            exists (uses : CUt) (u4 : ocaml_state) (use : Ut),
              run (CUEd.get_continuation_uses cue cont) n u3
              = Returned (Some uses) u4
              /\ run (CUd.get_uses uses) n u4 = Returned [use] v10
          else v10 = u3)
  end.

(* The middle: the list of lifted continuations is empty; [hp_f4] is [More]
   of a fuel, since lines 1737 and 2513 each take a unit of it and the run
   returns; [get_singleton] returns; the test of specialization passes. *)
Definition end_mid_holds (tr : body_trace) (ht : handler_trace)
    (em : end_mid) : Prop :=
  let eh := em_head em in
  let n := eh_n eh in
  (* 1818 *)
  run (DAd.get_and_clear_lifted_continuations (eh_dacc3 eh)) n (eh_v7 eh)
  = Returned (em_dacc4 em, []) (em_v8 em)
  (* 1737, 2513 *)
  /\ hp_f4 (ht_prep ht) = More (em_f5 em)
  (* 1738 *)
  /\ run (Kd.Map.get_singleton (eh_handlers eh)) n (em_v8 em)
     = Returned (em_single em) (em_v9 em)
  (* 1739 to 1805 *)
  /\ spec_test_passes (eh_cue_far eh) (em_dacc4 em) n (em_single em)
       (em_v9 em) (em_v10 em).

(* The rest: the nine computations of [end_k_text] on [dacc] and [data],
   from the state [v10]. In a trace, [data] is [head_data]. *)
Definition end_rest_holds (data : DTt) (dacc : DAt) (n : nat)
    (v10 : ocaml_state) (er : end_rest) : Prop :=
  (* 1861 to 1864 *)
  run
    (DAd.add_to_lifted_constant_accumulator None dacc
       (LC.consts_lifted_after_fork data))
    n v10
  = Returned (er_dacc5 er) (er_v11 er)
  (* 1865 to 1868 *)
  /\ run
       (DAd.add_to_lifted_constant_accumulator None (er_dacc5 er)
          (LC.prior_lifted_constants
             (LC.after_downwards_traversal_of_body_ data)))
       n (er_v11 er)
     = Returned (er_dacc6 er) (er_v12 er)
  (* 1873 to 1877 *)
  /\ run (remove_bound_text (LC.handlers data) (LC.cont_uses_env data)) n
       (er_v12 er)
     = Returned (er_cue_out er) (er_v13 er)
  (* 1878 *)
  /\ run (DAd.with_continuation_uses_env (er_dacc6 er) (er_cue_out er)) n
       (er_v13 er)
     = Returned (er_dacc7 er) (er_v14 er)
  (* 1880 to 1882; [create_handler_to_rebuild] is 1381 to 1462 *)
  /\ run
       (Kd.Map.mapi (LC.create_handler_to_rebuild data) (LC.handlers data))
       n (er_v14 er)
     = Returned (er_rebuilt er) (er_v15 er)
  (* 1883 to 1901 *)
  /\ run (DAd.map_flow_acc (er_dacc7 er) (epa_flow_text (er_rebuilt er))) n
       (er_v15 er)
     = Returned (er_dacc_e er) (er_v16 er)
  (* 1902 to 1904; [sort_handlers] is 1465 to 1511 *)
  /\ run (LC.sort_handlers data (er_rebuilt er)) n (er_v16 er)
     = Returned (er_groups er) (er_v17 er)
  (* 1911 *)
  /\ run (EPAd.extra_params (LC.invariant_extra_params_and_args data)) n
       (er_v17 er)
     = Returned (er_inv_params er) (er_v18 er)
  (* 1913 to 1917 *)
  /\ run
       (SEd.simplified_let_cont
          (SEd.mk_simplified_let_cont_handlers (LC.at_unit_toplevel data)
             (er_groups er) (LC.invariant_params data) (er_inv_params er))
          (LC.simplified_body data))
       n (er_v18 er)
     = Returned (er_se_e er) (er_u_e er).

(* A whole third trace, at the values of a first and a second trace. *)
Definition end_trace_holds (tr : body_trace) (ht : handler_trace)
    (et : end_trace) : Prop :=
  let em := et_mid et in
  let eh := em_head em in
  end_head_holds tr ht eh
  /\ end_mid_holds tr ht em
  /\ end_rest_holds (head_data tr ht eh) (em_dacc4 em) (eh_n eh) (em_v10 em)
       (et_rest et).

(* ======================================================================== *)
(* 3. The call of the [down_to_up], of the text                             *)
(* ======================================================================== *)

(* What a [down_to_up] is called on, and the state where it is called. *)
Record handed : Type := {
  hd_s : ocaml_state;
  hd_dacc : DAt;
  hd_se : SEt
}.

(* What [down_to_up] is called on at the end of a third trace, and where. *)
Definition trace_end_handed (et : end_trace) : handed :=
  let er := et_rest et in
  {| hd_s := er_u_e er; hd_dacc := er_dacc_e er; hd_se := er_se_e er |}.

(* The call of the outer call's [down_to_up] on what is handed (1918). *)
Definition end_computation (c : lc_call) (e : handed) : M (SEt * DAt) :=
  en_dtu c (hd_dacc e) (hd_se e).

(* ======================================================================== *)
(* 4. The two conditions                                                    *)
(* ======================================================================== *)

(* Each condition is about the run of the callback at the fuel [n], on
   [dacc1] and [se1], from the state [s1], and speaks of every head that
   starts so and satisfies [end_head_holds]. The first requires an empty list
   of lifted continuations; the second rules out specialization for two uses
   or more. No statement of this folder gives either condition of a run of
   the compiler. *)

(* After the head, if [DA.get_and_clear_lifted_continuations] (1818)
   returns, its list of continuations is empty. *)
Definition no_lifted_at (tr : body_trace) (ht : handler_trace) (n : nat)
    (dacc1 : DAt) (se1 : SEt) (s1 : ocaml_state) : Prop :=
  forall (eh : end_head) (x : DAt * list (DEt * OHt)) (u : ocaml_state),
    end_head_from eh n dacc1 se1 s1 -> end_head_holds tr ht eh ->
    run (DAd.get_and_clear_lifted_continuations (eh_dacc3 eh)) n (eh_v7 eh)
    = Returned x u ->
    snd x = [].

(* After the list of lifted continuations is empty (1818), [get_singleton]
   (1738) answers a continuation, [Kd.Set_.mem] (1742, 1743) answers [true]
   and [get_continuation_uses] (1746) answers a record of uses: then if
   [get_uses] (1754) returns, it answers fewer than two uses. *)
Definition not_specializing_at (tr : body_trace) (ht : handler_trace)
    (n : nat) (dacc1 : DAt) (se1 : SEt) (s1 : ocaml_state) : Prop :=
  forall (eh : end_head) (dacc4 : DAt) (v8 : ocaml_state)
    (cont : Kd.Map.key) (handler : HDt) (v9 : ocaml_state) (set : Kd.Set_.t)
    (u2 u3 : ocaml_state) (uses : CUt) (u4 : ocaml_state) (x : list Ut)
    (u5 : ocaml_state),
    end_head_from eh n dacc1 se1 s1 -> end_head_holds tr ht eh ->
    run (DAd.get_and_clear_lifted_continuations (eh_dacc3 eh)) n (eh_v7 eh)
    = Returned (dacc4, []) v8 ->
    run (Kd.Map.get_singleton (eh_handlers eh)) n v8
    = Returned (Some (cont, handler)) v9 ->
    run (DAd.continuations_to_specialize dacc4) n v9 = Returned set u2 ->
    run (Kd.Set_.mem cont set) n u2 = Returned true u3 ->
    run (CUEd.get_continuation_uses (eh_cue_far eh) cont) n u3
    = Returned (Some uses) u4 ->
    run (CUd.get_uses uses) n u4 = Returned x u5 ->
    not_two_or_more x.

(* ======================================================================== *)
(* 5. The statement                                                         *)
(* ======================================================================== *)

(* If the callback of the handler's call in a second trace returns at the
   fuel [n], under the two conditions, there is a third trace of that run,
   and the call of [down_to_up] on what it ends with returns the same answer
   at the same state. *)
Definition to_end_same_run_statement : Prop :=
  forall (c : lc_call) (f1 : fuel) (tr : body_trace) (ht : handler_trace)
    (n : nat) (dacc1 : DAt) (se1 : SEt) (s1 : ocaml_state) (r : SEt * DAt)
    (s' : ocaml_state),
    (* CR-someday mshinwell: These two premises leave out the runs in which
       the list of lifted continuations is not empty (the text then records
       their arities, 1825 to 1832, and gives line 1918 another [down_to_up],
       2516 to 2538), and those in which the test of specialization finds
       two uses or more (1762 to 1801). *)
    no_lifted_at tr ht n dacc1 se1 s1 ->
    not_specializing_at tr ht n dacc1 se1 s1 ->
    run (trace_handler_callback c f1 tr ht dacc1 se1) n s1 = Returned r s' ->
    exists et : end_trace,
      end_head_from (em_head (et_mid et)) n dacc1 se1 s1
      /\ end_trace_holds tr ht et
      /\ run (end_computation c (trace_end_handed et)) n
           (er_u_e (et_rest et))
         = Returned r s'.
