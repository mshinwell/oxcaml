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

(* CR mshinwell: the definition [end_rebuild_exn] writes out the
   record of a handler that the text of Simplify_let_cont_expr.v
   makes at its lines 2364 to 2373, and [end_head_holds_exn] says
   calls of the bodies of [simplify_handler] and [simplify_handlers]
   of that file (which begin at its lines 2049 and 2257) in the order
   of that text, each applied to fields of the records of the traces.
   That file follows
   middle_end/flambda2/simplify/simplify_let_cont_expr.ml (Git blob
   1e6776fc47b1065bac6f7441cda8d138509731a2), a file under the
   compiler's licence (LGPL-2.1 with the special exception on linking,
   the file LICENSE at the root of this repository). The head above
   is the MIT head of this folder. Which notice should this file
   carry: the donor's head, this one, or both with separately scoped
   notices? *)

(* This file states [to_end_exn_same_run_statement], proved in
   SimplifyLetContToEndExnTraceProofs.v: the third part of the walk, on the
   way down, of a [Let_cont] that is not recursive and whose handler stays an
   exception handler, from the callback of the handler's call
   ([trace_exn_handler_callback], SimplifyLetContToKeptExnHandlerTraceSpec.v)
   to the call of the [down_to_up] of the outer call. README.md explains the
   terms Rocq text of Simplify, walk and way down.

   If the callback returns at a fuel, and [no_lifted_at_exn] and
   [not_specializing_at_exn] hold, there is a third trace of that run: the
   computations of the text from line 2076 to line 1917, each returning at
   that fuel from the state where the one before ended. The call of the
   [down_to_up] on what the trace ends with then returns the same answer at
   the same state.

   The file restates the head of the third trace, the trace, the two
   conditions and the statement of SimplifyLetContToEndTraceSpec.v, whose
   head describes them, with [is_exn_handler] set to [true] in the record of
   the handler that the text makes (lines 2364 to 2373). Line numbers are
   those of Simplify_let_cont_expr.v. *)

From Stdlib Require Import ZArith List.
From Simplify Require Import Port_monad Kit_laws.
Require Simplify.Simplify_expr Simplify.Simplify_let_cont_expr.
From Simplify.decl Require Bound_parameters Continuation
  Continuation_extra_params_and_args Continuation_uses
  Continuation_uses_env Downwards_acc Downwards_env Flow Join_points
  Lifted_constant_state Lifted_cont_params One_continuation_use
  Original_handlers Simplified_expr Simplify_common.
(* The first trace, the closures and the second trace, the third trace
   where the handler is not an exception handler, and the second trace where
   it stays one. *)
From SimplifyAgainstModel Require Import
  SimplifyLetContToBodyTraceSpec SimplifyLetContToHandlerTextCopy
  SimplifyLetContToHandlerTraceSpec SimplifyLetContToEndTextCopy
  SimplifyLetContToEndTraceSpec SimplifyLetContToKeptExnHandlerTraceSpec.
Import ListNotations.

Local Abbreviation DAt := Simplify.decl.Downwards_acc.t.
Local Abbreviation DEt := Simplify.decl.Downwards_env.t.
Local Abbreviation SEt := Simplify.decl.Simplified_expr.t.
Local Abbreviation CUt := Simplify.decl.Continuation_uses.t.
Local Abbreviation Ut := Simplify.decl.One_continuation_use.t.
Local Abbreviation OHt := Simplify.decl.Original_handlers.t.
Local Abbreviation HDt := LC.handler_after_downwards_traversal.

(* ======================================================================== *)
(* 1. The third trace of a handler that stays an exception handler          *)
(* ======================================================================== *)

(* The record of the handler that the text makes (lines 2364 to 2373), at
   the values of the two traces and the simplified handler: [end_rebuild]
   (SimplifyLetContToEndTraceSpec.v) with [is_exn_handler] set to [true]. *)
Definition end_rebuild_exn (tr : body_trace) (ht : handler_trace)
    (se1 : SEt) : HDt :=
  let h1 := bt_head tr in
  {| LC.original := LC.Non_rec (handler_original h1);
     LC.params := th_params h1;
     LC.simplified_handler := se1;
     LC.is_exn_handler := true;
     LC.is_cold := hm_cold (hp_mid (ht_prep ht));
     LC.continuations_used := Kd.Set_.empty;
     LC.unbox_decisions := ht_decisions ht;
     LC.extra_params_and_args := JPd.extra_params_and_args (ht_join ht) |}.

(* The head of the third trace: [end_head_holds] with [end_rebuild_exn] in
   the place of [end_rebuild] in its last computation, the map of the one
   handler (line 2381). *)
Definition end_head_holds_exn (tr : body_trace) (ht : handler_trace)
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
  /\ run (Kd.Map.singleton (th_cont h1) (end_rebuild_exn tr ht (eh_se0 eh)))
       n (eh_v6 eh)
     = Returned (eh_handlers eh) (eh_v7 eh).

(* A whole third trace, at the values of a first and a second trace:
   [end_trace_holds] with the head above. *)
Definition end_trace_holds_exn (tr : body_trace) (ht : handler_trace)
    (et : end_trace) : Prop :=
  let em := et_mid et in
  let eh := em_head em in
  end_head_holds_exn tr ht eh
  /\ end_mid_holds tr ht em
  /\ end_rest_holds (head_data tr ht eh) (em_dacc4 em) (eh_n eh) (em_v10 em)
       (et_rest et).

(* ======================================================================== *)
(* 2. The two conditions                                                    *)
(* ======================================================================== *)

(* [no_lifted_at] and [not_specializing_at] of
   SimplifyLetContToEndTraceSpec.v, at the head above. No statement of this
   folder gives either condition of a run of the compiler. *)
Definition no_lifted_at_exn (tr : body_trace) (ht : handler_trace) (n : nat)
    (dacc1 : DAt) (se1 : SEt) (s1 : ocaml_state) : Prop :=
  forall (eh : end_head) (x : DAt * list (DEt * OHt)) (u : ocaml_state),
    end_head_from eh n dacc1 se1 s1 -> end_head_holds_exn tr ht eh ->
    run (DAd.get_and_clear_lifted_continuations (eh_dacc3 eh)) n (eh_v7 eh)
    = Returned x u ->
    snd x = [].

Definition not_specializing_at_exn (tr : body_trace) (ht : handler_trace)
    (n : nat) (dacc1 : DAt) (se1 : SEt) (s1 : ocaml_state) : Prop :=
  forall (eh : end_head) (dacc4 : DAt) (v8 : ocaml_state)
    (cont : Kd.Map.key) (handler : HDt) (v9 : ocaml_state) (set : Kd.Set_.t)
    (u2 u3 : ocaml_state) (uses : CUt) (u4 : ocaml_state) (x : list Ut)
    (u5 : ocaml_state),
    end_head_from eh n dacc1 se1 s1 -> end_head_holds_exn tr ht eh ->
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
(* 3. The statement                                                         *)
(* ======================================================================== *)

(* Under the two conditions below, if the callback returns [r] in state [s']
   at fuel [n], there is a third trace of that run. At the same fuel, the
   outer [down_to_up] on the trace's final values returns [r] in [s']. *)
Definition to_end_exn_same_run_statement : Prop :=
  forall (c : lc_call) (f1 : fuel) (tr : body_trace) (ht : handler_trace)
    (n : nat) (dacc1 : DAt) (se1 : SEt) (s1 : ocaml_state) (r : SEt * DAt)
    (s' : ocaml_state),
    (* CR-someday mshinwell: This premise leaves out runs in which
       [DA.get_and_clear_lifted_continuations] (line 1818) returns an
       accumulator paired with a nonempty list of lifted continuations. *)
    no_lifted_at_exn tr ht n dacc1 se1 s1 ->
    (* CR-someday mshinwell: This premise leaves out the runs in which the
       test of specialization finds two uses or more of the continuation
       (line 1754). *)
    not_specializing_at_exn tr ht n dacc1 se1 s1 ->
    run (trace_exn_handler_callback c f1 tr ht dacc1 se1) n s1
    = Returned r s' ->
    exists et : end_trace,
      end_head_from (em_head (et_mid et)) n dacc1 se1 s1
      /\ end_trace_holds_exn tr ht et
      /\ run (end_computation c (trace_end_handed et)) n
           (er_u_e (et_rest et))
         = Returned r s'.
