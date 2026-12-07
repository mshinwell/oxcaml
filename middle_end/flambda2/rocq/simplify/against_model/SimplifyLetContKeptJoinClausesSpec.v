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

(* CR mshinwell: the clause [let_cont_kept_join_asks_clause], with
   [kept_trace_join_asks] and the two definitions of the nest before
   it ([kept_handler_join_asks], [kept_after_body_join_asks]), is a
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

(* This file defines [let_cont_kept_join_asks_clause], the clause of [asks]
   in the induction over a term (SimplifyExprInductionSpec.v) for a
   [Let_cont] that is not recursive and whose handler is kept: what it asks
   of its run on the way down. README.md explains the terms reading, model
   and Rocq text of Simplify, and which join and which meet this file means.
   A trace records the calls of one part of the path of the text.

   Where [let_cont_kept_asks_clause] (SimplifyLetContKeptClausesSpec.v) asks
   [exits_admit] at the environment [target] of the handler, this clause asks
   [handler_env_joined] or [handler_env_unjoined]. These use [params_defined],
   [use_made] and [handler_made], with which the statement about
   [Join_points.compute_handler_env] (SimplifyJoinHandlerJoinSpec.v)
   concludes. The accumulator of the call on the handler must still have
   [target] as a reading, although the text calls [DE.with_code_age_relation],
   [DE.bump_current_level_scope] and [Unbox_continuation_params.make_decisions]
   before that call. [join_guarantees_on] is proved for the n-way join, under
   its premises (head of SimplifyLetContKeptJoinSpec.v).

   The proofs are in SimplifyLetContKeptJoinClausesProofs.v.
   1. [let_cont_kept_join_asks_gives_statement]: at [record_states], if
      held continuations keep their readings and [use_good] implies [good],
      the clause implies the kept alternative in the [asks] premise of
      [let_cont_both_down] (SimplifyLetContBothDownSpec.v).
   2. [let_cont_kept_join_asks_monotone_statement]: the clause is monotone in
      [A], what the terms inside ask. *)

From Stdlib Require Import ZArith List.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaValueSpec FlambdaSemanticsSpec FlambdaAlphaSpec FlambdaNominalSpec
  FlambdaBindersSpec FlambdaSubkindSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaBindingTime FlambdaTypingEnv FlambdaTypingEnvSpec
  FlambdaTypingEnvInvariantSpec FlambdaMeetSpec FlambdaMeetKeepsSpec
  FlambdaJoinEnv FlambdaJoinSpec FlambdaJoinInTermsSpec.
From Simplify Require Import Port_monad Kit_laws.
Require Simplify.Simplify_expr Simplify.Simplify_let_cont_expr.
From Simplify.decl Require Apply_cont_rewrite_id Continuation
  Downwards_acc Flambda Num_occurrences Or_unknown Simplified_expr
  Simplify_common.
From SimplifyAgainstModel Require Import FlambdaModelJoinOnRunsSpec
  FlambdaModelExitsSpec FlambdaModelJoinExitsSpec.
From SimplifyAgainstModel Require Import SimplifyJoinDefineSpec
  SimplifyJoinUseEnvSpec SimplifyJoinHandlerNoJoinSpec.
From SimplifyAgainstModel Require Import SimplifyExprStateLawsSpec
  SimplifyExprInductionSpec.
From SimplifyAgainstModel Require Import SimplifyLetContToBodyTraceSpec
  SimplifyLetContToHandlerTraceSpec SimplifyLetContToKeptHandlerTraceSpec
  SimplifyLetContToEndTraceSpec SimplifyLetContClausesSpec
  SimplifyLetContRecursiveClausesSpec SimplifyLetContKeptClausesSpec.
(* The modules that name the states come last. *)
From SimplifyAgainstModel Require Import SimplifyStatesSpec
  SimplifyCodesDecl SimplifyReachedSpec SimplifyTextCallsSpec.
Import ListNotations.

Local Abbreviation DAt := Simplify.decl.Downwards_acc.t.
Local Abbreviation SEt := Simplify.decl.Simplified_expr.t.
Local Abbreviation Kc := Simplify.decl.Continuation.t.
Local Abbreviation FlE := Simplify.decl.Flambda.Expr.t.
Local Abbreviation RIt := Simplify.decl.Apply_cont_rewrite_id.t.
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
(* 1. The nest of the clause of [asks], with the join                       *)
(* ======================================================================== *)

(* After the body hands [s0] and [dacc0] to its callback, every list that
   [uses_of] relates to the continuation is the applications in reverse
   order, the uses of the join's inputs are environments made of them
   ([use_made]), and [target] satisfies the contract of a join
   ([join_guarantees_on]) and [target_good]. No statement of this folder
   gives [handler_env_joined] of a run of the compiler. *)
Definition handler_env_joined (good : good_type) (uses_of : uses_of_type)
    (tenv : Typing_env.t) (tr : body_trace) (o : lc_opening)
    (s0 : ocaml_state) (dacc0 : DAt) (target : Typing_env.t) : Prop :=
  exists (applications : list (Typing_env.t * list simple)) (ids : list RIt)
    (use_ms : list Typing_env.t) (avoid : list variable)
    (inputs : join_inputs RIt) (analysis : Analysis.t RIt),
    (forall us : uses_type,
       uses_of s0 dacc0 (th_cont (bt_head tr)) us -> us = rev applications)
    /\ Forall (fun x => Typing_env.mem None tenv (Name_var x) = false)
         (lo_params o)
    /\ params_defined tenv (lo_params o) (map fst (lo_kinds o))
         (source inputs)
    /\ typing_env_well_formed (source inputs) = true
    /\ Forall2
         (fun application use_m =>
            use_made good (fst application) (lo_params o) (lo_kinds o)
              (snd application) use_m)
         applications use_ms
    /\ length ids = length use_ms
    /\ uses inputs = rev (combine ids use_ms)
    /\ join_guarantees_on
         (fun (_ : Index.t) (use : Typing_env.t) => run_with_values use)
         typing_env_invariant avoid inputs target analysis
    /\ target_good good use_good good (lo_params o) (rev applications) inputs
         target analysis.

(* After the body hands [s0] and [dacc0] to its callback, every list that
   [uses_of] relates to the continuation is the applications, [target]
   satisfies [handler_made] (SimplifyJoinHandlerNoJoinSpec.v), and [good] at
   an application implies [use_good] at [tenv], the property of the
   valuations at a use (SimplifyJoinUseEnvSpec.v). *)
Definition handler_env_unjoined (good : good_type) (uses_of : uses_of_type)
    (tenv : Typing_env.t) (tr : body_trace) (o : lc_opening)
    (s0 : ocaml_state) (dacc0 : DAt) (target : Typing_env.t) : Prop :=
  exists applications : list (Typing_env.t * list simple),
    (forall us : uses_type,
       uses_of s0 dacc0 (th_cont (bt_head tr)) us -> us = applications)
    /\ Forall (fun x => Typing_env.mem None tenv (Name_var x) = false)
         (lo_params o)
    /\ handler_made tenv (lo_params o) (lo_kinds o) target
    /\ forall (application : Typing_env.t * list simple)
         (statics : static_env) (valuation : env),
         In application applications ->
         good (fst application) statics valuation ->
         use_good tenv statics valuation.

(* At the call on the handler, for a second trace [ht], this is
   [kept_handler_asks] (SimplifyLetContKeptClausesSpec.v) with its
   [exits_admit] conjunct replaced by [handler_env_joined] or
   [handler_env_unjoined]. *)
Definition kept_handler_join_asks (St : states)
    (Rs : ocaml_state -> readings) (Xs : ocaml_state -> expr_readings)
    (Ss : ocaml_state -> switch_readings) (Wks : ocaml_state -> in_work)
    (good : good_type) (uses_of : uses_of_type) (kept : kept_type)
    (reads : reads_type) (A : asks_type) (s : ocaml_state) (dacc : DAt)
    (tenv : Typing_env.t) (metadata_of : Kc -> handler_metadata)
    (tr : body_trace) (o : lc_opening) (s0 : ocaml_state) (dacc0 : DAt)
    (body'' : FlambdaTermLanguage.expr) (ht : handler_trace) : Prop :=
  exists (target : Typing_env.t) (metadata_h : Kc -> handler_metadata),
    (handler_env_joined good uses_of tenv tr o s0 dacc0 target
     \/ handler_env_unjoined good uses_of tenv tr o s0 dacc0 target)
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

(* At whatever the body's [down_post] hands its callback, this is
   [kept_after_body_asks] with [kept_handler_join_asks] in the place of
   [kept_handler_asks]. *)
Definition kept_after_body_join_asks (St : states)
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
    not_lifting_at n dacc0 s0
    /\ uses_recorded_at tr n dacc0 se0 s0
    /\ sort_normal_at tr n dacc0 se0 s0
    /\ not_single_inlinable_at tr n dacc0 se0 s0
    /\ forall ht : handler_trace,
         head_from (hm_head (hp_mid (ht_prep ht))) n dacc0 se0 s0 ->
         kept_handler_trace_holds St tr ht ->
         handler_end_held St tr ht ->
         kept_handler_join_asks St Rs Xs Ss Wks good uses_of kept reads A s
           dacc tenv metadata_of tr o s0 dacc0 body'' ht.

(* For a whole first trace, this is [kept_trace_asks] with
   [kept_after_body_join_asks] in the place of [kept_after_body_asks]. *)
Definition kept_trace_join_asks (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings)
    (Ss : ocaml_state -> switch_readings) (Wks : ocaml_state -> in_work)
    (good : good_type) (covered : FlambdaTermLanguage.expr -> Prop)
    (uses_of : uses_of_type) (kept : kept_type) (reads : reads_type)
    (A : asks_type) (s : ocaml_state) (dacc : DAt) (tenv : Typing_env.t)
    (metadata_of : Kc -> handler_metadata) (e_m : FlambdaTermLanguage.expr)
    (tr : body_trace) : Prop :=
  create_answers_record tr
  /\ create_non_recursive_answers_constructor tr
  (* CR-someday mshinwell: This conjunct leaves out kept exception handlers.
     SimplifyLetContKeptExnClausesSpec.v states a separate clause for them. *)
  /\ th_is_exn (bt_head tr) = false
  /\ exists o : lc_opening,
       body_asks St Rs Xs covered uses_of reads A s tenv metadata_of e_m tr o
       /\ kept_after_body_join_asks St Rs Xs Ss Wks good uses_of kept reads A
            s dacc tenv metadata_of tr o.

(* ======================================================================== *)
(* 2. The clause of [asks], with the join                                   *)
(* ======================================================================== *)

(* The clause of [asks] at a [Let_cont] that is not recursive and whose
   handler is kept, under an environment made with or without a join. It is
   [let_cont_kept_asks_clause] with [kept_trace_join_asks] in the place of
   [kept_trace_asks]. *)
Definition let_cont_kept_join_asks_clause (St : states)
    (Rs : ocaml_state -> readings) (Xs : ocaml_state -> expr_readings)
    (Ss : ocaml_state -> switch_readings) (Wks : ocaml_state -> in_work)
    (good : good_type) (covered : FlambdaTermLanguage.expr -> Prop)
    (uses_of : uses_of_type) (kept : kept_type) (reads : reads_type)
    (A : asks_type) (s : ocaml_state) (dacc : DAt) (tenv : Typing_env.t)
    (metadata_of : Kc -> handler_metadata) (expr : FlE) (k_m : continuation)
    (h_m : continuation_handler) (body_m : FlambdaTermLanguage.expr) : Prop :=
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
            still_recording_from St c n s1
              (lc_term handler occurrences traps can_be_lifted)
            /\ forall tr : body_trace,
                 th_n (bt_head tr) = n ->
                 th_s1 (bt_head tr) = s1 ->
                 th_let_cont (bt_head tr)
                 = lc_term handler occurrences traps can_be_lifted ->
                 trace_holds St c tr ->
                 trace_end_held St c tr ->
                 kept_trace_join_asks St Rs Xs Ss Wks good covered uses_of
                   kept reads A s dacc tenv metadata_of
                   (Let_cont_non_recursive k_m h_m body_m) tr).

(* ======================================================================== *)
(* 3. The statements                                                        *)
(* ======================================================================== *)

(* The statement assumes that the readings of the continuations held do not
   change along the states of [record_states] ([reading_follows]) and that
   [use_good] implies [good]. Then the clause implies the kept clause; the
   statements of SimplifyLetContKeptJoinSpec.v give its [exits_admit]. *)
Definition let_cont_kept_join_asks_gives_statement : Prop :=
  forall (starts : run_start -> Prop) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings)
    (Ss : ocaml_state -> switch_readings) (Wks : ocaml_state -> in_work)
    (good : good_type) (covered : FlambdaTermLanguage.expr -> Prop)
    (uses_of : uses_of_type) (kept : kept_type) (reads : reads_type)
    (A : asks_type),
    let St := record_states starts in
    reading_follows St (fun s => cont_of (Xs s)) ->
    (forall (tenv : Typing_env.t) (statics : static_env) (valuation : env),
       use_good tenv statics valuation -> good tenv statics valuation) ->
    forall (s : ocaml_state) (dacc : DAt) (tenv : Typing_env.t)
      (metadata_of : Kc -> handler_metadata) (expr : FlE)
      (k_m : continuation) (h_m : continuation_handler)
      (body_m : FlambdaTermLanguage.expr),
      let_cont_kept_join_asks_clause St Rs Xs Ss Wks good covered uses_of
        kept reads A s dacc tenv metadata_of expr k_m h_m body_m ->
      let_cont_kept_asks_clause St Rs Xs Ss Wks good covered uses_of kept
        reads A s dacc tenv metadata_of expr k_m h_m body_m.

(* If [A] implies [A'] everywhere, the clause at [A] implies the clause at
   [A']. *)
Definition let_cont_kept_join_asks_monotone_statement : Prop :=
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
      let_cont_kept_join_asks_clause St Rs Xs Ss Wks good covered uses_of
        kept reads A s dacc tenv metadata_of expr k_m h_m body_m ->
      let_cont_kept_join_asks_clause St Rs Xs Ss Wks good covered uses_of
        kept reads A' s dacc tenv metadata_of expr k_m h_m body_m.
