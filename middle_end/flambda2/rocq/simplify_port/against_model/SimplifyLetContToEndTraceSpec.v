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

(* THE WAY DOWN OF A [Let_cont] THAT IS NOT RECURSIVE, THIRD PART OF
   THE WALK: from the callback of the handler's call of a second
   trace (SimplifyLetContToHandlerTraceSpec.v) to the call of the
   [down_to_up] given, by the calls of the text. Proved:
   SimplifyLetContToEndTraceProofs.v.

   WHAT IS STATED: one statement, [to_end_same_run_statement]. Where
   the text's own callback of the handler's call
   ([trace_handler_callback]: the closure of lines 2073 to 2085 given
   the closure of lines 2353 to 2398, at the values of a first and a
   second trace) RETURNS at an execution fuel, from a state, on an
   accumulator and a simplified handler: under the two conditions
   below, there is a third trace of that run, the computations of the
   text from line 2076 to line 1917, each returning at that fuel from
   the state where the one before ended; and the call of the
   [down_to_up] of the outer call (line 1918), on the
   accumulator and the simplified expression that the trace ends
   with, returned at that fuel, from the state where the trace ends,
   the same answer at the same state. ONE WAY; OF A NORMAL RETURN; AT
   ONE EXECUTION FUEL. Nothing is stated of a run that raises or that
   is out of fuel, and no converse.

   IT STATES NO FACT OF THE STATES: no [ok], no [stays] and no [held],
   of no state of the trace; the statement has no record of states.
   The two traces are carriers of values here: the statement has no
   premise about them (neither [trace_holds] nor
   [handler_trace_holds]) and none about the state, the accumulator
   or the simplified handler that the callback is called on.

   TWO CONDITIONS, EACH OF WHICH SELECTS ONE BRANCH OF THE RUN. Each is
   of the actual call of the run of the callback at the fuel, on the
   accumulator and the simplified handler, from the state, and each
   is in the form "where the declared call returns":
   (iii) [no_lifted_at]: after the seven computations of a head that
         starts so, where the declared
         [DA.get_and_clear_lifted_continuations] (1818) returns, the
         list of its answer is empty;
   (iv)  [not_specializing_at]: after that, in the test of
         specialization, after the declared [get_singleton] answered
         a continuation, [Set_.mem] answered [true] and
         [get_continuation_uses] answered a record of uses: where the
         declared [Continuation_uses.get_uses] (1754) returns, its
         answer is not a list of two uses or more.
   Each is of every head whose equations hold from that start (and
   (iv) of every such run of the test after it): no uniqueness of a
   head is used. NO INSTANCE OF THE CONDITIONS IS SUPPLIED.

   THE PATHS THAT THE TRACE DOES NOT TAKE.
   - A LIFTED LIST THAT IS NOT EMPTY: the text records the arity of
     each lifted continuation (1825 to 1832) and gives the call of
     line 1918 another [down_to_up], made by
     [after_downwards_traversal_of_body] (2516 to 2538). Not taken,
     by (iii).
   - TWO USES OR MORE IN THE TEST OF SPECIALIZATION: the text goes to
     [compute_specialized_continuation_handlers] (1762 to 1801). Not
     taken, by (iv).
   - THE TWO FATAL ERRORS of that test (1749: no record of uses;
     1757: an empty list of uses). THEY ARE NOT ASSUMED AWAY: a fatal
     error does not return, by the landed rule
     [fatal_errorf_args_never_returns] (Kit_laws.v), so a run that
     returned did not go there. That rule says that a fatal error
     does not return whatever its printing does; it does not say that
     the printing ends.
   THE THREE WAYS IN WHICH THE TEST OF SPECIALIZATION PASSES are all
   in the trace ([spec_test_passes]): [get_singleton] answers [None]
   (1738, 1805); [Set_.mem] answers [false] (1742, 1743, 1804); the
   list of uses is one use (1746, 1754, 1759 to 1761).

   THE EXTRA UNIT OF FUEL IS DERIVED FROM THE RETURN. The closure of
   the second trace has the structural fuel [More (hp_f4 ...)].
   [after_downwards_traversal_of_body_and_handlers] takes one unit
   (1815); [down_to_up_for_lifted_continuations] (2513) and
   [specialize_continuation_if_needed] (1737) each ask one more of
   what is left. Where [hp_f4] is [Out] the text is out of fuel
   there, and a computation that is out of fuel does not return. So
   the trace has that [hp_f4] is [More] of a fuel ([em_f5]); it is
   not assumed.

   THE THIRD TRACE has three parts ([end_head], [end_mid],
   [end_rest]): seven computations; then two and the test of
   specialization (no computation, two or four); then nine. Thirteen
   of the eighteen are declared first-order calls. FIVE ARE
   SUB-EXPRESSIONS TAKEN WHOLE, each a declared call that is given a
   function, or a function of the text that has such calls; of these
   the trace says that they returned and nothing of what they do:
   [exit_flow_text] (2076, 2077); [remove_bound_text] (1873 to 1877);
   [Map.mapi] at the text's [create_handler_to_rebuild] (1880 to
   1882; that function is 1381 to 1462); [DA.map_flow_acc] at
   [epa_flow_text] (1883 to 1901); the text's [sort_handlers] (1902
   to 1904; that function is 1465 to 1511). What the declared
   [simplified_let_cont] (1917) is given is made by the declared
   maker [mk_simplified_let_cont_handlers] (1913 to 1915).
   THE CLOSURE OF LINES 1840 TO 1918 is written out by a generator, in
   SimplifyLetContToEndTextCopy.v ([end_k_text]); three short
   sub-expressions are typed here. That each is the sub-expression of
   the text is compared by Rocq, by conversion, where the proof uses
   it; neither the generator nor the typing shows it.

   NO READING IS TAKEN: nothing here is read as a term or an
   environment of the model. No instance of a condition is supplied.

   THE LINES are of Simplify_let_cont_expr.v of the Rocq text. *)

From Stdlib Require Import ZArith List.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.Simplify_expr SimplifyPort.Simplify_let_cont_expr.
From SimplifyPort.decl Require Bound_parameters Continuation
  Continuation_extra_params_and_args Continuation_uses
  Continuation_uses_env Downwards_acc Downwards_env Flow Join_points
  Lifted_constant_state Lifted_cont_params One_continuation_use
  Original_handlers Simplified_expr Simplify_common.
(* The first trace; the closures and the second trace; the closure
   written out for the third. No file of the states is required
   here. *)
From SimplifyPortAgainstModel Require Import
  SimplifyLetContToBodyTraceSpec SimplifyLetContToHandlerTextCopy
  SimplifyLetContToHandlerTraceSpec SimplifyLetContToEndTextCopy.
Import ListNotations.

Module SEd := SimplifyPort.decl.Simplified_expr.

Local Abbreviation DAt := SimplifyPort.decl.Downwards_acc.t.
Local Abbreviation DEt := SimplifyPort.decl.Downwards_env.t.
Local Abbreviation SEt := SimplifyPort.decl.Simplified_expr.t.
Local Abbreviation Kc := SimplifyPort.decl.Continuation.t.
Local Abbreviation BPs := SimplifyPort.decl.Bound_parameters.t.
Local Abbreviation LCSt := SimplifyPort.decl.Lifted_constant_state.t.
Local Abbreviation CUEt := SimplifyPort.decl.Continuation_uses_env.t.
Local Abbreviation CUt := SimplifyPort.decl.Continuation_uses.t.
Local Abbreviation Ut := SimplifyPort.decl.One_continuation_use.t.
Local Abbreviation FAt := SimplifyPort.decl.Flow.Acc.t.
Local Abbreviation OHt := SimplifyPort.decl.Original_handlers.t.
(* The record of a handler after the way down, and the record of the
   data, of the text. *)
Local Abbreviation HDt := LC.handler_after_downwards_traversal.
Local Abbreviation DTt :=
  LC.after_downwards_traversal_of_body_and_handlers_data.
(* The handlers made on the way up of the declarations. *)
Local Abbreviation SHt := SimplifyPort.decl.Simplified_expr.simplified_handler_.
Local Abbreviation SGt :=
  SimplifyPort.decl.Simplified_expr.simplified_handlers_group.

(* ======================================================================== *)
(* 1. Three short sub-expressions of the text, typed here                   *)
(* ======================================================================== *)

(* THE LONGER ONE ([end_k_text], the closure of lines 1840 to 1918) is
   in SimplifyLetContToEndTextCopy.v, written out by a generator. The
   three below are typed by hand; Rocq compares them too with the
   text, by conversion, where the proof uses them. *)

(* The accumulator that has left the continuation, as the callback of
   the handler's call has it (2076, 2077): [DA.map_flow_acc] at the
   declared [Flow.Acc.exit_continuation] given the continuation. *)
Definition exit_flow_text (dacc : DAt) (cont : Kc) : M DAt :=
  DAd.map_flow_acc dacc (FAd.exit_continuation cont).

(* The uses of the continuations that the handlers bind, taken out of
   an environment of uses (1873 to 1877): the fold over the handlers
   at the function that the text gives it. *)
Definition remove_bound_text (handlers : Kd.Map.t HDt) (cue : CUEt)
    : M CUEt :=
  Kd.Map.fold (fun cont _ cont_uses_env => CUEd.remove cont_uses_env cont)
    handlers cue.

(* The function that the text gives [DA.map_flow_acc] (1885 to 1900):
   the fold over the handlers made, which adds to the accumulator of
   the flow the extra parameters and arguments of each. *)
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

(* THE RECORD OF THE HANDLER THAT THE TEXT MAKES (2364 to 2373), at the
   values of the two traces and the simplified handler that the
   callback is called on. *)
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

(* THE RECORD OF THE DATA THAT THE TEXT MAKES (2383 to 2395), at the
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

(* THE VALUES AND THE STATES OF ONE RUN OF THE PATH, IN THREE PARTS.
   THE HEAD: the execution fuel; what the callback of the handler is
   called on and the state where it is called; then what the first
   seven computations answered and where each ended. *)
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

(* THE MIDDLE: the accumulator after the lifted list is taken and the
   state there; the unit of fuel that is left; what [get_singleton]
   answered and the state there; the state where the test of
   specialization ends. *)
Record end_mid : Type := {
  em_head : end_head;
  em_dacc4 : DAt;
  em_v8 : ocaml_state;
  em_f5 : fuel;
  em_single : option (Kd.Map.key * HDt);
  em_v9 : ocaml_state;
  em_v10 : ocaml_state
}.

(* THE REST: what the nine computations of the closure of lines 1840
   to 1918 answered and where each ended. The last two answers and
   the last state are what the [down_to_up] is called on, and where. *)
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

(* THE WHOLE. *)
Record end_trace : Type := {
  et_mid : end_mid;
  et_rest : end_rest
}.

(* A list that is not of two elements or more. *)
Definition not_two_or_more {A : Type} (l : list A) : Prop :=
  match l with
  | _ :: _ :: _ => False
  | _ => True
  end.

(* A HEAD STARTS at an execution fuel, on an accumulator and a
   simplified handler, from a state. *)
Definition end_head_from (eh : end_head) (n : nat) (dacc1 : DAt) (se1 : SEt)
    (s1 : ocaml_state) : Prop :=
  eh_n eh = n /\ eh_dacc0 eh = dacc1 /\ eh_se0 eh = se1 /\ eh_s0 eh = s1.

(* The data of a head. *)
Definition head_data (tr : body_trace) (ht : handler_trace) (eh : end_head)
    : DTt :=
  end_data tr ht (eh_consts_fork eh) (eh_cue_far eh) (eh_handlers eh).

(* THE HEAD: seven computations, each run at the fuel of the head from
   the state where the one before ended. The lines are of
   Simplify_let_cont_expr.v of the Rocq text. *)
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

(* THE TEST OF SPECIALIZATION PASSES (1738 to 1805), from the state
   [v9] where [get_singleton] answered [single], to the state [v10]:
   it answered [None]; or it answered a continuation, and the
   declared [Set_.mem] (1742, 1743) answered [false]; or that
   answered [true], the declared [get_continuation_uses] (1746)
   answered a record of uses and the declared [get_uses] (1754)
   answered one use. *)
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

(* THE MIDDLE: the lifted list is taken and is empty; the unit of fuel
   that the two functions after it ask is there; [get_singleton]; the
   test of specialization passes. *)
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

(* THE REST: the nine computations of the closure of lines 1840 to
   1918, on the accumulator [dacc] and the data [data], from the
   state [v10]. (In a trace the data are [head_data]: their fields
   are values of the two traces and of the head.) *)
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
  (* 1880 to 1882 *)
  /\ run
       (Kd.Map.mapi (LC.create_handler_to_rebuild data) (LC.handlers data))
       n (er_v14 er)
     = Returned (er_rebuilt er) (er_v15 er)
  (* 1883 to 1901 *)
  /\ run (DAd.map_flow_acc (er_dacc7 er) (epa_flow_text (er_rebuilt er))) n
       (er_v15 er)
     = Returned (er_dacc_e er) (er_v16 er)
  (* 1902 to 1904 *)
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

(* A THIRD TRACE, WHOLE, at the values of a first and a second trace. *)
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

(* WHAT A [down_to_up] IS HANDED, and where: a state, an accumulator
   and a simplified expression. *)
Record handed : Type := {
  hd_s : ocaml_state;
  hd_dacc : DAt;
  hd_se : SEt
}.

(* WHAT THE [down_to_up] IS HANDED AT THE END OF A THIRD TRACE, and
   where. *)
Definition trace_end_handed (et : end_trace) : handed :=
  let er := et_rest et in
  {| hd_s := er_u_e er; hd_dacc := er_dacc_e er; hd_se := er_se_e er |}.

(* The computation of the call of the [down_to_up] of the outer call
   on what is handed (1918). *)
Definition end_computation (c : lc_call) (e : handed) : M (SEt * DAt) :=
  en_dtu c (hd_dacc e) (hd_se e).

(* ======================================================================== *)
(* 4. The two conditions                                                    *)
(* ======================================================================== *)

(* TWO CONDITIONS, EACH OF WHICH SELECTS ONE BRANCH OF THE RUN: each is
   of the actual call of the run of the callback of the handler at
   the fuel [n], on [dacc1] and [se1], from the state [s1]. *)

(* (iii) After the seven computations of a head that starts so: where
   the declared [DA.get_and_clear_lifted_continuations] (1818)
   returns, the list of its answer is empty. *)
Definition no_lifted_at (tr : body_trace) (ht : handler_trace) (n : nat)
    (dacc1 : DAt) (se1 : SEt) (s1 : ocaml_state) : Prop :=
  forall (eh : end_head) (x : DAt * list (DEt * OHt)) (u : ocaml_state),
    end_head_from eh n dacc1 se1 s1 -> end_head_holds tr ht eh ->
    run (DAd.get_and_clear_lifted_continuations (eh_dacc3 eh)) n (eh_v7 eh)
    = Returned x u ->
    snd x = [].

(* (iv) After that, in the test of specialization, after
   [get_singleton] (1738) answered a continuation, [Set_.mem] (1742,
   1743) answered [true] and [get_continuation_uses] (1746) answered
   a record of uses: where the declared [Continuation_uses.get_uses]
   (1754) returns, its answer is not a list of two uses or more. *)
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

(* FROM THE CALLBACK OF THE HANDLER TO THE CALL OF THE [down_to_up], IN
   ONE RUN: where the callback of the handler's call of a second
   trace returned at a fuel, under the two conditions: a third trace
   of that run, whole; and the call of the [down_to_up] of the outer
   call on what the trace ends with returned the same answer
   at the same state, at that fuel. No fact of the states. *)
Definition to_end_same_run_statement : Prop :=
  forall (c : lc_call) (f1 : fuel) (tr : body_trace) (ht : handler_trace)
    (n : nat) (dacc1 : DAt) (se1 : SEt) (s1 : ocaml_state) (r : SEt * DAt)
    (s' : ocaml_state),
    no_lifted_at tr ht n dacc1 se1 s1 ->
    not_specializing_at tr ht n dacc1 se1 s1 ->
    run (trace_handler_callback c f1 tr ht dacc1 se1) n s1 = Returned r s' ->
    exists et : end_trace,
      end_head_from (em_head (et_mid et)) n dacc1 se1 s1
      /\ end_trace_holds tr ht et
      /\ run (end_computation c (trace_end_handed et)) n
           (er_u_e (et_rest et))
         = Returned r s'.
