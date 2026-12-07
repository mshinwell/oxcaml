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

(* CR mshinwell: the clause [let_cont_symbols_asks_clause], with
   [trace_symbols_asks] and the two definitions of the nest
   before it ([handler_symbols_asks],
   [after_body_symbols_asks]), is a nest over the way of the
   text of [simplify_let_cont] (Simplify_let_cont_expr.v): the call
   [Expr.descr], then the three traces of the files
   SimplifyLetContToBodyTraceSpec.v,
   SimplifyLetContToHandlerTraceSpec.v and
   SimplifyLetContToEndTraceSpec.v, taken by name, in the order of
   that text. It writes out no call of that text itself (the calls
   are in the traces, whose files have their own CR). It is a
   predicate of these proofs, and no transcription of that text as a
   function.
   That file follows
   middle_end/flambda2/simplify/simplify_let_cont_expr.ml (Git blob
   1e6776fc47b1065bac6f7441cda8d138509731a2), a file under the
   compiler's licence (LGPL-2.1 with the special exception on linking,
   the file LICENSE at the root of this repository). The head above
   is the MIT head of this folder. Which notice should this file
   carry: the donor's head, this one, or both with separately scoped
   notices? *)

(* This file defines a clause of [asks] for the induction over a term
   (SimplifyExprInductionSpec.v), at a [Let_cont] that is not recursive and
   whose handler is simplified under the environment of its one inlinable
   use: [let_cont_symbols_asks_clause]. It is [let_cont_asks_clause]
   (SimplifyLetContClausesSpec.v) with one change, at the call on the
   handler. There the text adds to the environment of the use the constants
   lifted after the fork, which is the [Let_cont]
   ([DE.add_lifted_constant_state], in [Join_points.compute_handler_env]).
   Where such a constant defines a symbol that the environment of the use
   does not know, [use_made] does not hold of a reading that knows that
   symbol. This clause asks [use_made_with]
   (SimplifyJoinHandlerOneUseMadeWithSpec.v) instead, which lets the
   environment of the handler also know some list of symbols with their
   types. Both clauses give premises on the call to [Expr.descr] and use
   three traces for the calls inside [simplify_let_cont]. README.md explains
   the terms the way down, nest of premises on calls and the choice.

   The statements, proved in SimplifyLetContSymbolsClausesProofs.v:
   - [let_cont_asks_gives_symbols_statement]: [let_cont_asks_clause] gives
     [let_cont_symbols_asks_clause], with no symbol, so a choice may take
     this clause where it has the other.
   - [let_cont_symbols_asks_monotone_statement]: the clause is monotone in
     [A]. *)

From Stdlib Require Import ZArith List.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaValueSpec FlambdaSemanticsSpec FlambdaAlphaSpec FlambdaNominalSpec
  FlambdaBindersSpec FlambdaSubkindSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaBindingTime FlambdaTypingEnv FlambdaTypingEnvSpec
  FlambdaTypingEnvInvariantSpec FlambdaMeetSpec.
From Simplify Require Import Port_monad Kit_laws.
Require Simplify.Simplify_expr Simplify.Simplify_let_cont_expr.
From Simplify.decl Require Continuation Downwards_acc Flambda
  Num_occurrences Or_unknown Simplified_expr Simplify_common.
From SimplifyAgainstModel Require Import SimplifyExprStateLawsSpec
  SimplifyJoinUseEnvSpec SimplifyJoinHandlerOneUseMadeWithSpec
  SimplifyExprInductionSpec.
From SimplifyAgainstModel Require Import SimplifyLetContToBodyTraceSpec
  SimplifyLetContToHandlerTraceSpec SimplifyLetContToEndTraceSpec
  SimplifyLetContClausesSpec.
(* The files that define the states are imported last. *)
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
(* 1. The nest, with the symbols                                            *)
(* ======================================================================== *)

(* This is [handler_asks] (SimplifyLetContClausesSpec.v) at the call on the
   handler, after a second trace [ht], with [use_made_with] in the place of
   [use_made], for some list of symbols and no extra parameter. *)
Definition handler_symbols_asks (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings)
    (Ss : ocaml_state -> switch_readings) (Wks : ocaml_state -> in_work)
    (good : good_type) (uses_of : uses_of_type) (kept : kept_type)
    (reads : reads_type) (A : asks_type) (s : ocaml_state) (dacc : DAt)
    (tenv : Typing_env.t) (metadata_of : Kc -> handler_metadata)
    (tr : body_trace) (o : lc_opening) (s0 : ocaml_state) (dacc0 : DAt)
    (se0 : SEt) (ht : handler_trace) : Prop :=
  exists (tenv_use : Typing_env.t) (args : list simple)
    (symbols : list (symbol * flambda_type)) (target : Typing_env.t)
    (metadata_h : Kc -> handler_metadata),
    (forall us : uses_type,
       uses_of s0 dacc0 (th_cont (bt_head tr)) us ->
       us = [(tenv_use, args)])
    /\ Forall
         (fun x => Typing_env.mem None tenv_use (Name_var x) = false)
         (lo_params o)
    /\ use_made_with good tenv_use (lo_params o) [] (lo_kinds o) args symbols
         target
    /\ reads (ht_u34 ht) (th_hexpr (bt_head tr)) (lo_handler o)
    /\ accumulator_reads (Rs (ht_u34 ht)) (ht_dacc_h ht) target
    /\ typing_env_fits target
    /\ (forall k : Kc, uses_of (ht_u34 ht) (ht_dacc_h ht) k [])
    /\ A (ht_u34 ht) (ht_dacc_h ht) target metadata_h
         (th_hexpr (bt_head tr)) (lo_handler o)
    /\ (forall k : Kc, held St s k -> metadata_h k = metadata_of k)
    /\ after_handler_asks St Rs Xs Ss Wks good uses_of kept s dacc tenv tr o
         s0 dacc0 se0 ht target metadata_h.

(* This is [after_body_asks], for what the way down on the body may hand its
   callback ([down_post]), with [handler_symbols_asks] in the place of
   [handler_asks]. *)
Definition after_body_symbols_asks (St : states)
    (Rs : ocaml_state -> readings) (Xs : ocaml_state -> expr_readings)
    (Ss : ocaml_state -> switch_readings) (Wks : ocaml_state -> in_work)
    (good : good_type) (uses_of : uses_of_type) (kept : kept_type)
    (reads : reads_type) (A : asks_type) (s : ocaml_state) (dacc : DAt)
    (tenv : Typing_env.t) (metadata_of : Kc -> handler_metadata)
    (tr : body_trace) (o : lc_opening) : Prop :=
  let n := th_n (bt_head tr) in
  forall (s0 : ocaml_state) (dacc0 : DAt) (se0 : SEt),
    ok St s0 ->
    stays St (bt_t26 tr) s0 ->
    down_post St Rs Xs Ss Wks good uses_of kept (body_world tenv o)
      (bt_t26 tr) (bt_dacc_body tr) (th_body (bt_head tr)) s0 dacc0 se0 ->
    (* CR-someday mshinwell: [not_lifting_at], [uses_recorded_at],
       [sort_normal_at] and [single_inlinable_at] leave out the runs in
       which Simplify is lifting out of a continuation, the lookup of the
       uses returns [None], the sort is not [Normal_or_exn], or the join
       does not report a single inlinable use. *)
    not_lifting_at n dacc0 s0
    /\ uses_recorded_at tr n dacc0 se0 s0
    /\ sort_normal_at tr n dacc0 se0 s0
    /\ single_inlinable_at tr n dacc0 se0 s0
    /\ forall ht : handler_trace,
         head_from (hm_head (hp_mid (ht_prep ht))) n dacc0 se0 s0 ->
         handler_trace_holds St tr ht ->
         handler_end_held St tr ht ->
         handler_symbols_asks St Rs Xs Ss Wks good uses_of kept reads A s
           dacc tenv metadata_of tr o s0 dacc0 se0 ht.

(* This is [trace_asks], what the clause asks of a first trace, with
   [after_body_symbols_asks] in the place of [after_body_asks]. *)
Definition trace_symbols_asks (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings)
    (Ss : ocaml_state -> switch_readings) (Wks : ocaml_state -> in_work)
    (good : good_type) (covered : FlambdaTermLanguage.expr -> Prop)
    (uses_of : uses_of_type) (kept : kept_type) (reads : reads_type)
    (A : asks_type) (s : ocaml_state) (dacc : DAt) (tenv : Typing_env.t)
    (metadata_of : Kc -> handler_metadata) (e_m : FlambdaTermLanguage.expr)
    (tr : body_trace) : Prop :=
  create_answers_record tr
  /\ create_non_recursive_answers_constructor tr
  /\ exists o : lc_opening,
       body_asks St Rs Xs covered uses_of reads A s tenv metadata_of e_m tr o
       /\ after_body_symbols_asks St Rs Xs Ss Wks good uses_of kept reads A s
            dacc tenv metadata_of tr o.

(* ======================================================================== *)
(* 2. The clause of [asks], with the symbols                                *)
(* ======================================================================== *)

(* The clause of [asks]. It is [let_cont_asks_clause]
   (SimplifyLetContClausesSpec.v), with [trace_symbols_asks] in the place of
   [trace_asks]. *)
Definition let_cont_symbols_asks_clause (St : states)
    (Rs : ocaml_state -> readings) (Xs : ocaml_state -> expr_readings)
    (Ss : ocaml_state -> switch_readings) (Wks : ocaml_state -> in_work)
    (good : good_type) (covered : FlambdaTermLanguage.expr -> Prop)
    (uses_of : uses_of_type) (kept : kept_type) (reads : reads_type)
    (A : asks_type) (s : ocaml_state) (dacc : DAt) (tenv : Typing_env.t)
    (metadata_of : Kc -> handler_metadata) (expr : FlE) (k_m : continuation)
    (h_m : continuation_handler) (body_m : FlambdaTermLanguage.expr) : Prop :=
  (* CR-someday mshinwell: This conjunct leaves out the outer calls at which
     [uses_of] gives a continuation held at [s] a list of uses that is not
     empty. *)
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
            (* CR-someday mshinwell: [still_recording_from] leaves out the
               runs in which the replay answers [Replayed]. *)
            still_recording_from St c n s1
              (lc_term handler occurrences traps can_be_lifted)
            /\ forall tr : body_trace,
                 th_n (bt_head tr) = n ->
                 th_s1 (bt_head tr) = s1 ->
                 th_let_cont (bt_head tr)
                 = lc_term handler occurrences traps can_be_lifted ->
                 trace_holds St c tr ->
                 trace_end_held St c tr ->
                 trace_symbols_asks St Rs Xs Ss Wks good covered uses_of kept
                   reads A s dacc tenv metadata_of
                   (Let_cont_non_recursive k_m h_m body_m) tr).

(* ======================================================================== *)
(* 3. The statements of the clause                                          *)
(* ======================================================================== *)

(* [let_cont_asks_clause] gives [let_cont_symbols_asks_clause], since
   [use_made] is [use_made_with] with no extra parameter and no symbol. *)
Definition let_cont_asks_gives_symbols_statement : Prop :=
  forall (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings)
    (Ss : ocaml_state -> switch_readings) (Wks : ocaml_state -> in_work)
    (good : good_type) (covered : FlambdaTermLanguage.expr -> Prop)
    (uses_of : uses_of_type) (kept : kept_type) (reads : reads_type)
    (A : asks_type) (s : ocaml_state) (dacc : DAt) (tenv : Typing_env.t)
    (metadata_of : Kc -> handler_metadata) (expr : FlE)
    (k_m : continuation) (h_m : continuation_handler)
    (body_m : FlambdaTermLanguage.expr),
    let_cont_asks_clause St Rs Xs Ss Wks good covered uses_of kept reads A s
      dacc tenv metadata_of expr k_m h_m body_m ->
    let_cont_symbols_asks_clause St Rs Xs Ss Wks good covered uses_of kept
      reads A s dacc tenv metadata_of expr k_m h_m body_m.

(* The clause is monotone in [A], what it asks of the terms inside. *)
Definition let_cont_symbols_asks_monotone_statement : Prop :=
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
      let_cont_symbols_asks_clause St Rs Xs Ss Wks good covered uses_of kept
        reads A s dacc tenv metadata_of expr k_m h_m body_m ->
      let_cont_symbols_asks_clause St Rs Xs Ss Wks good covered uses_of kept
        reads A' s dacc tenv metadata_of expr k_m h_m body_m.
