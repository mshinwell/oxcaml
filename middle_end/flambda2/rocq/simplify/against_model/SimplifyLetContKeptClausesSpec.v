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

(* CR mshinwell: the clause [let_cont_kept_asks_clause], with
   [kept_trace_asks] and the four definitions before it, is a nest
   over the way of the text of [simplify_let_cont]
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

(* This file defines [let_cont_kept_asks_clause], the clause of the
   induction over a term (SimplifyExprInductionSpec.v) for a [Let_cont]
   that is not recursive and whose handler is kept: what such a term asks
   of its run on the way down. It is an arm of the choice of
   SimplifyExprCorrectSpec.v, beside [let_cont_asks_clause]
   (SimplifyLetContClausesSpec.v), where the handler is put at its one use.
   SimplifyLetContKeptDownSpec.v states the case of the induction here.
   [let_cont_kept_asks_monotone_statement] says that if [A] implies [A']
   everywhere, the clause at [A] gives the clause at [A'].

   Where [Expr.descr] answers such a [Let_cont], the clause sets conditions
   on the traces of [simplify_let_cont] to the body, to the kept handler
   and to the call of the [down_to_up]. A trace records how the calls of
   one part of the text returned. The clause asks its conditions of each
   trace that satisfies the definitions of its trace file, and does not
   say that a trace exists. On this arm the join's answer does not say
   "a single inlinable use" and the handler is not an exception handler.
   Every exit of the body by the continuation must allow the handler's
   environment [target] ([exits_admit]): with values that the handler
   accepts bound to its parameters, the exit starts the handler under
   [target]. README.md explains the terms reading, accumulator and Rocq
   text of Simplify, and which join and which meet are meant. *)

From Stdlib Require Import ZArith List.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaValueSpec FlambdaSemanticsSpec FlambdaAlphaSpec FlambdaNominalSpec
  FlambdaBindersSpec FlambdaSubkindSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaBindingTime FlambdaTypingEnv FlambdaTypingEnvSpec
  FlambdaTypingEnvInvariantSpec FlambdaMeetSpec FlambdaMeetKeepsSpec.
From Simplify Require Import Port_monad Kit_laws.
Require Simplify.Simplify_expr Simplify.Simplify_let_cont_expr.
From Simplify.decl Require Continuation Downwards_acc Flambda
  Num_occurrences Or_unknown Simplified_expr Simplify_common.
From SimplifyAgainstModel Require Import FlambdaModelExitsSpec.
From SimplifyAgainstModel Require Import SimplifyExprStateLawsSpec
  SimplifyExprInductionSpec.
From SimplifyAgainstModel Require Import SimplifyLetContToBodyTraceSpec
  SimplifyLetContToHandlerTraceSpec SimplifyLetContToKeptHandlerTraceSpec
  SimplifyLetContToEndTraceSpec SimplifyLetContClausesSpec
  SimplifyLetContRecursiveClausesSpec.
(* The names of the states are imported last. *)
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

(* ======================================================================== *)
(* 1. The nest of the clause of [asks]                                      *)
(* ======================================================================== *)

(* At the call of the [down_to_up], for a third trace [et], this is
   [end_asks] (SimplifyLetContClausesSpec.v), except that the data of the
   [Let_cont] are asked around [body''], a variant of the body ([variant]:
   equal up to renaming), and around each variant of the handler whose data
   [se3] has. *)
Definition kept_end_asks (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings)
    (Ss : ocaml_state -> switch_readings) (Wks : ocaml_state -> in_work)
    (good : good_type) (uses_of : uses_of_type) (kept : kept_type)
    (s : ocaml_state) (dacc : DAt) (tenv : Typing_env.t) (o : lc_opening)
    (s0 : ocaml_state) (dacc0 : DAt) (body'' : FlambdaTermLanguage.expr)
    (target : Typing_env.t) (s3 : ocaml_state) (dacc3 : DAt) (se3 : SEt)
    (et : end_trace) : Prop :=
  let e := trace_end_handed et in
  ok St (hd_s e)
  /\ stays St s3 (hd_s e)
  /\ held St (hd_s e) (hd_dacc e, hd_se e)
  /\ (forall (k : Kc) (us_b us_h : uses_type),
        held St s k ->
        uses_of s0 dacc0 k us_b ->
        uses_of s3 dacc3 k us_h ->
        uses_of (hd_s e) (hd_dacc e) k (us_b ++ us_h))
  /\ kept s dacc (hd_s e) (hd_dacc e)
  /\ forall handler'' : FlambdaTermLanguage.expr,
       variant (lo_handler o) handler'' ->
       term_data (Rs s3) (Xs s3) (Ss s3) (Wks s3) good handler'' target se3 ->
       term_data (Rs (hd_s e)) (Xs (hd_s e)) (Ss (hd_s e)) (Wks (hd_s e))
         good (lo_term o handler'' body'') tenv (hd_se e).

(* For inputs to the handler callback satisfying [ok], [stays] and
   [down_post], the two branch conditions hold at the fuel of [tr]. Every
   matching end trace must satisfy [kept_end_asks]. *)
Definition kept_after_handler_asks (St : states)
    (Rs : ocaml_state -> readings) (Xs : ocaml_state -> expr_readings)
    (Ss : ocaml_state -> switch_readings) (Wks : ocaml_state -> in_work)
    (good : good_type) (uses_of : uses_of_type) (kept : kept_type)
    (s : ocaml_state) (dacc : DAt) (tenv : Typing_env.t) (tr : body_trace)
    (o : lc_opening) (s0 : ocaml_state) (dacc0 : DAt)
    (body'' : FlambdaTermLanguage.expr) (ht : handler_trace) (target : Typing_env.t)
    (metadata_h : Kc -> handler_metadata) : Prop :=
  let n := th_n (bt_head tr) in
  forall (s3 : ocaml_state) (dacc3 : DAt) (se3 : SEt),
    ok St s3 ->
    stays St (ht_u34 ht) s3 ->
    down_post St Rs Xs Ss Wks good uses_of kept
      (handler_world target o metadata_h) (ht_u34 ht) (ht_dacc_h ht)
      (th_hexpr (bt_head tr)) s3 dacc3 se3 ->
    (* CR-someday mshinwell: [no_lifted_at] and [not_specializing_at] leave out
       the runs in which the callback finds lifted continuations after the kept
       handler, or takes the branch of specialization. *)
    no_lifted_at tr ht n dacc3 se3 s3
    /\ not_specializing_at tr ht n dacc3 se3 s3
    /\ forall et : end_trace,
         end_head_from (em_head (et_mid et)) n dacc3 se3 s3 ->
         end_trace_holds tr ht et ->
         kept_end_asks St Rs Xs Ss Wks good uses_of kept s dacc tenv o s0
           dacc0 body'' target s3 dacc3 se3 et.

(* At the call on the handler, for a second trace [ht], there are [target]
   and [metadata_h] such that every exit of [body''] by the continuation
   admits [target] ([exits_admit]), [target] keeps [tenv]
   ([typing_env_kept]), the accumulator of the call has [target] as a
   reading, [uses_of] relates each continuation to the empty list, the
   handler asks [A] under [metadata_h], and [kept_after_handler_asks]
   holds. *)
Definition kept_handler_asks (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings)
    (Ss : ocaml_state -> switch_readings) (Wks : ocaml_state -> in_work)
    (good : good_type) (uses_of : uses_of_type) (kept : kept_type)
    (reads : reads_type) (A : asks_type) (s : ocaml_state) (dacc : DAt)
    (tenv : Typing_env.t) (metadata_of : Kc -> handler_metadata)
    (tr : body_trace) (o : lc_opening) (s0 : ocaml_state) (dacc0 : DAt)
    (body'' : FlambdaTermLanguage.expr) (ht : handler_trace) : Prop :=
  exists (target : Typing_env.t) (metadata_h : Kc -> handler_metadata),
    (* CR-someday mshinwell: [exits_admit] leaves out the runs in which an exit
       that meets its premises lacks a static binding that [target] requires.
       No statement of this folder gives that binding for a symbol lifted after
       the fork that no use knew. *)
    (forall outers : list (Typing_env.t * env),
       outers_known tenv outers ->
       exits_admit (within_all good outers) (within_all good outers) tenv
         body'' (lo_k o) (lo_params o) (lo_metadata o) target)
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

(* For inputs to the body callback satisfying [ok], [stays] and
   [down_post_at] for [body''], the four branch conditions hold at the fuel
   of [tr]. Each matching kept trace satisfying [handler_end_held] must
   satisfy [kept_handler_asks]. *)
Definition kept_after_body_asks (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings)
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
         kept_handler_asks St Rs Xs Ss Wks good uses_of kept reads A s dacc
           tenv metadata_of tr o s0 dacc0 body'' ht.

(* A first trace [tr] satisfies the claims [create_answers_record] and
   [create_non_recursive_answers_constructor] on declared constructors, its
   handler is not an exception handler, and for some opening [o] it
   satisfies [body_asks] (SimplifyLetContClausesSpec.v) and
   [kept_after_body_asks]. *)
Definition kept_trace_asks (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings)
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
       /\ kept_after_body_asks St Rs Xs Ss Wks good uses_of kept reads A s
            dacc tenv metadata_of tr o.

(* ======================================================================== *)
(* 2. The clause of [asks]                                                  *)
(* ======================================================================== *)

(* The clause of [asks] at a [Let_cont] that is not recursive and whose
   handler is kept, where [A] is what the terms inside ask. It is
   [let_cont_asks_clause] (SimplifyLetContClausesSpec.v) with
   [kept_trace_asks] in place of [trace_asks]. No statement of this folder
   gives this clause of a run of the compiler. *)
Definition let_cont_kept_asks_clause (St : states)
    (Rs : ocaml_state -> readings) (Xs : ocaml_state -> expr_readings)
    (Ss : ocaml_state -> switch_readings) (Wks : ocaml_state -> in_work)
    (good : good_type) (covered : FlambdaTermLanguage.expr -> Prop)
    (uses_of : uses_of_type) (kept : kept_type) (reads : reads_type)
    (A : asks_type) (s : ocaml_state) (dacc : DAt) (tenv : Typing_env.t)
    (metadata_of : Kc -> handler_metadata) (expr : FlE) (k_m : continuation)
    (h_m : continuation_handler) (body_m : FlambdaTermLanguage.expr) : Prop :=
  (* CR-someday mshinwell: This clause excludes a nonempty use list at the
     outer call for a continuation held there. *)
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
                 kept_trace_asks St Rs Xs Ss Wks good covered uses_of kept
                   reads A s dacc tenv metadata_of
                   (Let_cont_non_recursive k_m h_m body_m) tr).

(* The clause at [A] gives the clause at a larger [A']: [A] occurs in it
   only at the body and the handler, and never in the premise of an
   implication. *)
Definition let_cont_kept_asks_monotone_statement : Prop :=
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
      let_cont_kept_asks_clause St Rs Xs Ss Wks good covered uses_of kept
        reads A s dacc tenv metadata_of expr k_m h_m body_m ->
      let_cont_kept_asks_clause St Rs Xs Ss Wks good covered uses_of kept
        reads A' s dacc tenv metadata_of expr k_m h_m body_m.
