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

(* CR mshinwell: the clause [let_cont_kept_extra_asks_clause], with
   [kept_extra_trace_asks] and the two definitions before it, is a
   nest over the way of the text of [simplify_let_cont]
   (Simplify_let_cont_expr.v): the call [Expr.descr], then the three
   traces of the files SimplifyLetContToBodyTraceSpec.v,
   SimplifyLetContToKeptHandlerTraceSpec.v and
   SimplifyLetContToEndTraceSpec.v, taken by name, in the order of
   that text. It writes out no call of that text itself (the calls
   are in the traces, whose files have their own CR). It is a
   predicate of these proofs, and no transcription of that text as a
   function. That file follows
   middle_end/flambda2/simplify/simplify_let_cont_expr.ml (Git blob
   1e6776fc47b1065bac6f7441cda8d138509731a2), a file under the
   compiler's licence (LGPL-2.1 with the special exception on linking,
   the file LICENSE at the root of this repository). The head above
   is the MIT head of this folder. Which notice should this file
   carry: the donor's head, this one, or both with separately scoped
   notices? *)

(* This clause of the induction of SimplifyExprInductionSpec.v is for the
   way down (Simplify's downward pass) of a [Let_cont] that is not recursive
   and whose handler is kept; it allows extra parameters. The case of the
   induction at this clause is in SimplifyLetContKeptExtraDownSpec.v.
   README.md explains the model, the Rocq text of Simplify and the join.

   The clause is the kept clause [let_cont_kept_asks_clause] of
   SimplifyLetContKeptClausesSpec.v with one change, at the call on the
   handler: in place of the model's [exits_admit] it asks
   [exits_admit_masked] of FlambdaModelLetContExtraMaskedSpec.v. Under the
   premises of that definition, at an exit by the continuation, at least one
   list of values may be passed for the extra parameters, and each such list,
   bound with the parameters, gives a start under the handler's environment
   at which the handler's free variables keep their values. After the
   join the text makes that environment with
   [Unbox_continuation_params.make_decisions], which defines an extra
   variable for each part of a parameter that it unboxes
   (simplify/unboxing/unbox_continuation_params.ml, build_unboxing_denv.ml).
   The model's rules with [exits_admit], which binds the parameters and no
   other, do not serve such a handler (FlambdaModelLetContExtraDownSpec.v).

   The file states that the kept clause gives this one
   ([let_cont_kept_asks_gives_extra_statement]) and that the clause is
   monotone in [A], what is asked of the terms inside
   ([let_cont_kept_extra_asks_monotone_statement]). *)

From Stdlib Require Import ZArith List.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaValueSpec FlambdaSemanticsSpec FlambdaExitWorldSpec FlambdaAlphaSpec
  FlambdaNominalSpec FlambdaBindersSpec FlambdaSubkindSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaBindingTime FlambdaTypingEnv FlambdaTypingEnvSpec
  FlambdaTypingEnvInvariantSpec FlambdaMeetSpec FlambdaMeetKeepsSpec.
From Simplify Require Import Port_monad Kit_laws.
Require Simplify.Simplify_expr Simplify.Simplify_let_cont_expr.
From Simplify.decl Require Continuation Downwards_acc Flambda
  Num_occurrences Or_unknown Simplified_expr Simplify_common.
From SimplifyAgainstModel Require Import FlambdaModelExitsSpec
  FlambdaModelLetContExtraSpec FlambdaModelLetContExtraMaskedSpec.
From SimplifyAgainstModel Require Import SimplifyExprStateLawsSpec
  SimplifyExprInductionSpec.
From SimplifyAgainstModel Require Import SimplifyLetContToBodyTraceSpec
  SimplifyLetContToHandlerTraceSpec SimplifyLetContToKeptHandlerTraceSpec
  SimplifyLetContToEndTraceSpec SimplifyLetContClausesSpec
  SimplifyLetContRecursiveClausesSpec SimplifyLetContKeptClausesSpec.
(* The files that name the states come last. *)
From SimplifyAgainstModel Require Import SimplifyStatesSpec
  SimplifyCodesDecl SimplifyReachedSpec SimplifyTextCallsSpec.
Import ListNotations.

Local Abbreviation DAt := Simplify.decl.Downwards_acc.t.
Local Abbreviation SEt := Simplify.decl.Simplified_expr.t.
Local Abbreviation Kc := Simplify.decl.Continuation.t.
Local Abbreviation FlE := Simplify.decl.Flambda.Expr.t.
Local Abbreviation NRHt :=
  Simplify.decl.Flambda.Non_recursive_let_cont_handler.t.
Local Abbreviation OCCt :=
  (Simplify.decl.Or_unknown.t Simplify.decl.Num_occurrences.t).
Local Abbreviation dtu_type :=
  (Simplify.decl.Simplify_common.down_to_up SEt).
Local Abbreviation uses_of_type :=
  (ocaml_state -> DAt -> Kc -> uses_type -> Prop).
Local Abbreviation kept_type :=
  (ocaml_state -> DAt -> ocaml_state -> DAt -> Prop).
Local Abbreviation reads_type :=
  (ocaml_state -> FlE -> FlambdaTermLanguage.expr -> Prop).
Local Abbreviation asks_type :=
  (ocaml_state -> DAt -> Typing_env.t -> (Kc -> handler_metadata) -> FlE ->
   FlambdaTermLanguage.expr -> Prop).
Local Abbreviation passes_type :=
  (env -> exit_world -> list value -> Prop).

(* ======================================================================== *)
(* 1. The nest of the clause of [asks]                                      *)
(* ======================================================================== *)

(* At the call on the handler of a second trace [ht]: [kept_handler_asks]
   with [exits_admit_masked] in place of [exits_admit], for some extra
   parameters [extra], a predicate [passes] on the starting variables, the
   exit and a list of extra values, and each alpha-equivalent [handler'']. No
   statement of this folder gives [exits_admit_masked] for the extra arguments
   that the compiler passes to this handler. *)
(* CR-someday mshinwell: [extra] and [passes] are not tied to the run. No
   statement says which extra parameters the join and [make_decisions] add
   here, nor which values may be passed for them. *)
Definition kept_extra_handler_asks (St : states)
    (Rs : ocaml_state -> readings) (Xs : ocaml_state -> expr_readings)
    (Ss : ocaml_state -> switch_readings) (Wks : ocaml_state -> in_work)
    (good : good_type) (uses_of : uses_of_type) (kept : kept_type)
    (reads : reads_type) (A : asks_type) (s : ocaml_state) (dacc : DAt)
    (tenv : Typing_env.t) (metadata_of : Kc -> handler_metadata)
    (tr : body_trace) (o : lc_opening) (s0 : ocaml_state) (dacc0 : DAt)
    (body'' : FlambdaTermLanguage.expr) (ht : handler_trace) : Prop :=
  exists (target : Typing_env.t) (metadata_h : Kc -> handler_metadata)
    (extra : list variable) (passes : passes_type),
    (forall (outers : list (Typing_env.t * env))
       (handler'' : FlambdaTermLanguage.expr),
       outers_known tenv outers ->
       variant (lo_handler o) handler'' ->
       exits_admit_masked (within_all good outers) (within_all good outers)
         tenv body'' (lo_k o) (lo_params o) (lo_metadata o) handler'' extra
         passes target)
    /\ typing_env_kept tenv target
    /\ (forall sm : simple,
          Typing_env.mem_simple (Some FlambdaBindingTime.Name_mode.normal)
            tenv sm
          = true ->
          Typing_env.mem_simple (Some FlambdaBindingTime.Name_mode.normal)
            target sm
          = true)
    /\ reads (ht_u34 ht) (th_hexpr (bt_head tr)) (lo_handler o)
    /\ accumulator_reads (Rs (ht_u34 ht)) (ht_dacc_h ht) target
    /\ typing_env_fits target
    /\ (forall k : Kc, uses_of (ht_u34 ht) (ht_dacc_h ht) k [])
    /\ A (ht_u34 ht) (ht_dacc_h ht) target metadata_h
         (th_hexpr (bt_head tr)) (lo_handler o)
    /\ (forall k : Kc, held St s k -> metadata_h k = metadata_of k)
    /\ kept_after_handler_asks St Rs Xs Ss Wks good uses_of kept s dacc tenv
         tr o s0 dacc0 body'' ht target metadata_h.

(* For whatever the body's [down_post] passes to its callback:
   [kept_after_body_asks] with [kept_extra_handler_asks] in place of
   [kept_handler_asks]. *)
Definition kept_extra_after_body_asks (St : states)
    (Rs : ocaml_state -> readings) (Xs : ocaml_state -> expr_readings)
    (Ss : ocaml_state -> switch_readings) (Wks : ocaml_state -> in_work)
    (good : good_type) (uses_of : uses_of_type) (kept : kept_type)
    (reads : reads_type) (A : asks_type) (s : ocaml_state) (dacc : DAt)
    (tenv : Typing_env.t) (metadata_of : Kc -> handler_metadata)
    (tr : body_trace) (o : lc_opening) : Prop :=
  let n := th_n (bt_head tr) in
  forall (s0 : ocaml_state) (dacc0 : DAt) (se0 : SEt)
    (body'' : FlambdaTermLanguage.expr),
    ok St s0 ->
    stays St (bt_t26 tr) s0 ->
    down_post_at St Rs Xs Ss Wks good uses_of kept (body_world tenv o)
      (bt_t26 tr) (bt_dacc_body tr) s0 dacc0 se0 body'' ->
    (* CR-someday mshinwell: [not_lifting_at], [uses_recorded_at],
       [sort_normal_at] and [not_single_inlinable_at] leave out the runs in
       which Simplify is lifting out of a continuation, the lookup of the uses
       returns [None], the sort is not [Normal_or_exn], or the join reports a
       single inlinable use. *)
    not_lifting_at n dacc0 s0
    /\ uses_recorded_at tr n dacc0 se0 s0
    /\ sort_normal_at tr n dacc0 se0 s0
    /\ not_single_inlinable_at tr n dacc0 se0 s0
    /\ forall ht : handler_trace,
         head_from (hm_head (hp_mid (ht_prep ht))) n dacc0 se0 s0 ->
         kept_handler_trace_holds St tr ht ->
         handler_end_held St tr ht ->
         kept_extra_handler_asks St Rs Xs Ss Wks good uses_of kept reads A s
           dacc tenv metadata_of tr o s0 dacc0 body'' ht.

(* Of a whole first trace: [kept_trace_asks] with
   [kept_extra_after_body_asks] in place of [kept_after_body_asks]. *)
Definition kept_extra_trace_asks (St : states)
    (Rs : ocaml_state -> readings) (Xs : ocaml_state -> expr_readings)
    (Ss : ocaml_state -> switch_readings) (Wks : ocaml_state -> in_work)
    (good : good_type) (covered : FlambdaTermLanguage.expr -> Prop)
    (uses_of : uses_of_type) (kept : kept_type) (reads : reads_type)
    (A : asks_type) (s : ocaml_state) (dacc : DAt) (tenv : Typing_env.t)
    (metadata_of : Kc -> handler_metadata) (e_m : FlambdaTermLanguage.expr)
    (tr : body_trace) : Prop :=
  create_answers_record tr
  /\ create_non_recursive_answers_constructor tr
  (* CR-someday mshinwell: This conjunct leaves out a kept handler that is
     an exception handler. *)
  /\ th_is_exn (bt_head tr) = false
  /\ exists o : lc_opening,
       body_asks St Rs Xs covered uses_of reads A s tenv metadata_of e_m tr o
       /\ kept_extra_after_body_asks St Rs Xs Ss Wks good uses_of kept reads
            A s dacc tenv metadata_of tr o.

(* ======================================================================== *)
(* 2. The clause of [asks]                                                  *)
(* ======================================================================== *)

(* The clause itself; [A] is what is asked of the terms inside. It is
   [let_cont_kept_asks_clause] with [kept_extra_trace_asks] in place of
   [kept_trace_asks]. No statement of this folder gives this clause of a run of
   the compiler. *)
Definition let_cont_kept_extra_asks_clause (St : states)
    (Rs : ocaml_state -> readings) (Xs : ocaml_state -> expr_readings)
    (Ss : ocaml_state -> switch_readings) (Wks : ocaml_state -> in_work)
    (good : good_type) (covered : FlambdaTermLanguage.expr -> Prop)
    (uses_of : uses_of_type) (kept : kept_type) (reads : reads_type)
    (A : asks_type) (s : ocaml_state) (dacc : DAt) (tenv : Typing_env.t)
    (metadata_of : Kc -> handler_metadata) (expr : FlE) (k_m : continuation)
    (h_m : continuation_handler) (body_m : FlambdaTermLanguage.expr) : Prop :=
  (* CR-someday mshinwell: The conjunct on [uses_of] leaves out the outer calls
     at which [uses_of] gives a continuation held at [s] a list of uses that is
     not empty. *)
  (forall (k : Kc) (us : uses_type),
     held St s k -> uses_of s dacc k us -> us = [])
  /\ later_ok St s expr (Simplify.decl.Flambda.Expr.descr expr)
       (fun _ d s1 =>
          forall (handler : NRHt) (occurrences : OCCt)
            (traps can_be_lifted : bool) (down_to_up : dtu_type) (n : nat),
            d
            = Simplify.decl.Flambda.Let_cont
                (lc_term handler occurrences traps can_be_lifted) ->
            let c := {| en_s := s; en_dacc := dacc; en_dtu := down_to_up |} in
            (* CR-someday mshinwell: [still_recording_from] leaves out the runs
               in which the replay answers [Replayed]. *)
            still_recording_from St c n s1
              (lc_term handler occurrences traps can_be_lifted)
            /\ forall tr : body_trace,
                 th_n (bt_head tr) = n ->
                 th_s1 (bt_head tr) = s1 ->
                 th_let_cont (bt_head tr)
                 = lc_term handler occurrences traps can_be_lifted ->
                 trace_holds St c tr ->
                 trace_end_held St c tr ->
                 kept_extra_trace_asks St Rs Xs Ss Wks good covered uses_of
                   kept reads A s dacc tenv metadata_of
                   (Let_cont_non_recursive k_m h_m body_m) tr).

(* ======================================================================== *)
(* 3. The statements of the clause                                          *)
(* ======================================================================== *)

(* The kept clause gives this one, with no extra parameter and [passes] true
   only of the empty list, by [exits_admit_masked_plain_statement] of
   FlambdaModelLetContExtraDownSpec.v. *)
Definition let_cont_kept_asks_gives_extra_statement : Prop :=
  forall (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings)
    (Ss : ocaml_state -> switch_readings) (Wks : ocaml_state -> in_work)
    (good : good_type) (covered : FlambdaTermLanguage.expr -> Prop)
    (uses_of : uses_of_type) (kept : kept_type) (reads : reads_type)
    (A : asks_type) (s : ocaml_state) (dacc : DAt) (tenv : Typing_env.t)
    (metadata_of : Kc -> handler_metadata) (expr : FlE)
    (k_m : continuation) (h_m : continuation_handler)
    (body_m : FlambdaTermLanguage.expr),
    let_cont_kept_asks_clause St Rs Xs Ss Wks good covered uses_of kept reads
      A s dacc tenv metadata_of expr k_m h_m body_m ->
    let_cont_kept_extra_asks_clause St Rs Xs Ss Wks good covered uses_of kept
      reads A s dacc tenv metadata_of expr k_m h_m body_m.

(* If [A] implies [A'] everywhere, the clause with [A] implies the clause
   with [A']: [A] occurs in it only at the body and the handler, positively. *)
Definition let_cont_kept_extra_asks_monotone_statement : Prop :=
  forall (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings)
    (Ss : ocaml_state -> switch_readings) (Wks : ocaml_state -> in_work)
    (good : good_type) (covered : FlambdaTermLanguage.expr -> Prop)
    (uses_of : uses_of_type) (kept : kept_type) (reads : reads_type)
    (A A' : asks_type),
    (forall (s : ocaml_state) (dacc : DAt) (tenv : Typing_env.t)
       (metadata_of : Kc -> handler_metadata) (expr : FlE)
       (e_m : FlambdaTermLanguage.expr),
       A s dacc tenv metadata_of expr e_m ->
       A' s dacc tenv metadata_of expr e_m) ->
    forall (s : ocaml_state) (dacc : DAt) (tenv : Typing_env.t)
      (metadata_of : Kc -> handler_metadata) (expr : FlE)
      (k_m : continuation) (h_m : continuation_handler)
      (body_m : FlambdaTermLanguage.expr),
      let_cont_kept_extra_asks_clause St Rs Xs Ss Wks good covered uses_of
        kept reads A s dacc tenv metadata_of expr k_m h_m body_m ->
      let_cont_kept_extra_asks_clause St Rs Xs Ss Wks good covered uses_of
        kept reads A' s dacc tenv metadata_of expr k_m h_m body_m.
