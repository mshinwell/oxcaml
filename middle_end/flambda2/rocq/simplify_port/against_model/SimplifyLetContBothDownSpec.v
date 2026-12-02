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

(* THE WAY DOWN OF A [Let_cont] THAT IS NOT RECURSIVE, WITH THE TWO
   FORMS OF ITS CLAUSE: THE CASE OF THE INDUCTION OVER A TERM
   (SimplifyExprInductionSpec.v) for a choice whose [asks] gives, at
   such a [Let_cont], the clause of the inlined form OR the clause of
   the kept form. The statements only; the proofs are in
   SimplifyLetContBothDownProofs.v.

   WHAT IS STATED, at the states of record.
   1. ONE RUN, AT THE INLINED FORM ([let_cont_down_run_statement]):
      the statement of one run of SimplifyLetContKeptDownSpec.v with
      the clause [let_cont_asks_clause]
      (SimplifyLetContClausesSpec.v: the join's answer says "a single
      inlinable use", and the handler is simplified under an
      environment made of that use). It is what the proof of
      [let_cont_down] (SimplifyLetContDownProofs.v) shows of one run,
      stated by itself; that file is not changed.
   2. THE PREMISE [down_case] OF THE INDUCTION AT [is_let_cont]
      ([let_cont_both_down_statement]): for every [reads] that gives
      the clause of [reads] and every [asks] that gives ONE OF THE
      TWO CLAUSES at such a term. From 1 and from the run of the
      kept form ([let_cont_kept_down_run]).
   WHY "OR", WHERE THE CASE OF THE WAY UP ASKS ITS TWO CLAUSES
   TOGETHER (SimplifyLetContBothUpSpec.v): each clause of the way
   down asks, of the call of the join on its path, where that call
   returns, what its answer says ("a single inlinable use" in one,
   not that in the other). The two do not hold together of a path
   where that call returns. So who gives the clause says which form
   the run of the term takes.

   THE ONE CHOICE (SimplifyExprCorrectSpec.v) HAS THE TWO FORMS: its
   arm of [asks] at a [Let_cont] that is not recursive is one clause
   OR the other, and its case of the way down of a [Let_cont]
   (SimplifyLetContCorrectProofs.v) applies [let_cont_both_down].

   THE PREMISES: those of [let_cont_down_statement]
   (SimplifyLetContDownSpec.v) and the third keeping of
   [let_cont_kept_down_statement] (SimplifyLetContKeptDownSpec.v).

   This file follows no file of the compiler: it names functions of
   the Rocq text of Simplify and writes out none of them.

   WHICH JOIN AND WHICH MEET are meant in this file: README.md of this
   folder, at those words. *)

From Stdlib Require Import ZArith List.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaValueSpec FlambdaSemanticsSpec FlambdaAlphaSpec FlambdaNominalSpec
  FlambdaBindersSpec FlambdaSubkindSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaBindingTime FlambdaTypingEnv FlambdaTypingEnvSpec
  FlambdaTypingEnvInvariantSpec FlambdaMeetSpec.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.Simplify_expr SimplifyPort.Simplify_let_cont_expr.
From SimplifyPort.decl Require Continuation Downwards_acc Flambda
  Num_occurrences Or_unknown Simplified_expr Simplify_common
  Simplify_let_cont_expr.
From SimplifyPortAgainstModel Require Import SimplifyExprStateLawsSpec
  SimplifyJoinUseEnvSpec SimplifyExprInductionSpec.
From SimplifyPortAgainstModel Require Import SimplifyLetContToBodyTraceSpec
  SimplifyLetContToHandlerTraceSpec SimplifyLetContToKeptHandlerTraceSpec
  SimplifyLetContToEndTraceSpec SimplifyLetContClausesSpec
  SimplifyLetContKeptClausesSpec SimplifyLetContDownSpec
  SimplifyLetContKeptDownSpec.
(* The names of the states, last. *)
From SimplifyPortAgainstModel Require Import SimplifyStatesSpec
  SimplifyCodesDecl SimplifyReachedSpec SimplifyTextCallsSpec.
Import ListNotations.

Local Abbreviation DAt := SimplifyPort.decl.Downwards_acc.t.
Local Abbreviation SEt := SimplifyPort.decl.Simplified_expr.t.
Local Abbreviation Kc := SimplifyPort.decl.Continuation.t.
Local Abbreviation FlE := SimplifyPort.decl.Flambda.Expr.t.
Local Abbreviation NRHt :=
  SimplifyPort.decl.Flambda.Non_recursive_let_cont_handler.t.
Local Abbreviation OCCt :=
  (SimplifyPort.decl.Or_unknown.t SimplifyPort.decl.Num_occurrences.t).
Local Abbreviation dtu_type :=
  (SimplifyPort.decl.Simplify_common.down_to_up SEt).
Local Abbreviation uses_of_type :=
  (ocaml_state -> DAt -> Kc -> uses_type -> Prop).
Local Abbreviation kept_type :=
  (ocaml_state -> DAt -> ocaml_state -> DAt -> Prop).
Local Abbreviation reads_type :=
  (ocaml_state -> FlE -> FlambdaModel.expr -> Prop).
Local Abbreviation asks_type :=
  (ocaml_state -> DAt -> Typing_env.t -> (Kc -> handler_metadata) -> FlE ->
   FlambdaModel.expr -> Prop).

(* ======================================================================== *)
(* 1. One run at the inlined form                                           *)
(* ======================================================================== *)

(* ONE RUN OF THE WAY DOWN AT A [Let_cont] WHOSE HANDLER IS PUT AT ITS
   ONE USE, at the states of record: the statement of one run of
   SimplifyLetContKeptDownSpec.v, with the clause
   [let_cont_asks_clause] of SimplifyLetContClausesSpec.v in the
   place of the kept one, the premise that [use_good] gives [good],
   and without the third keeping. *)
Definition let_cont_down_run_statement : Prop :=
  forall (starts : run_start -> Prop) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings)
    (Ss : ocaml_state -> switch_readings) (Wks : ocaml_state -> in_work)
    (Us : ocaml_state -> up_readings)
    (Ws : ocaml_state -> rewrite_readings)
    (Is : ocaml_state -> inline_readings) (good : good_type)
    (covered : FlambdaModel.expr -> Prop) (uses_of : uses_of_type)
    (kept : kept_type) (reads : reads_type) (asks : asks_type)
    (answers_of : answers_of_type)
    (answers_ok :
       FlambdaModel.expr -> FlambdaModelExitsSpec.answers -> Prop)
    (asks_up :
       ocaml_state -> SimplifyPort.decl.Upwards_acc.t -> Typing_env.t ->
       SEt -> FlambdaModel.expr -> Prop)
    (acc_ok : ocaml_state -> SimplifyPort.decl.Upwards_acc.t -> Prop),
    let St := record_states starts in
    (* The reading of a continuation held follows the states. *)
    reading_follows St (fun s => cont_of (Xs s)) ->
    (* [use_good] gives [good]. *)
    (forall (tenv : Typing_env.t) (statics : static_env) (valuation : env),
       use_good tenv statics valuation -> good tenv statics valuation) ->
    (* The claim of text and the two keepings. *)
    let_cont_text St ->
    enter_flow_keeps St ->
    lifting_fold_keeps St ->
    forall f : fuel,
      down_below St Rs Xs Ss Wks Us Ws Is good covered uses_of kept reads
        asks answers_of answers_ok asks_up acc_ok f ->
      forall (w : down_world) (dacc : DAt) (expr : FlE)
        (down_to_up : dtu_type) (n : nat) (s : ocaml_state)
        (out : SEt * DAt) (s' : ocaml_state) (k_m : continuation)
        (h_m : continuation_handler) (body_m : FlambdaModel.expr),
        ok St s ->
        held St s (dacc, expr) ->
        dw_term w = Let_cont_non_recursive k_m h_m body_m ->
        let_cont_reads_clause St s expr ->
        typing_env_fits (dw_tenv w) ->
        (forall k : Kc, uses_of s dacc k (dw_old w k)) ->
        let_cont_asks_clause St Rs Xs Ss Wks good covered uses_of kept reads
          asks s dacc (dw_tenv w) (dw_metadata_of w) expr k_m h_m body_m ->
        run (SimplifyPort.Simplify_expr.simplify_expr f dacc expr down_to_up)
          n s
        = Returned out s' ->
        exists (s1 : ocaml_state) (dacc1 : DAt) (se : SEt),
          ok St s1
          /\ stays St s s1
          /\ down_post St Rs Xs Ss Wks good uses_of kept w s dacc expr s1
               dacc1 se
          /\ run (down_to_up dacc1 se) n s1 = Returned out s'.

(* ======================================================================== *)
(* 2. The case with the two forms                                           *)
(* ======================================================================== *)

(* THE WAY DOWN AT A [Let_cont] THAT IS NOT RECURSIVE, WHERE [asks]
   GIVES ONE OF THE TWO CLAUSES, at the states of record: for every
   [reads] that gives the clause of [reads] and every [asks] that
   gives, at such a term, the clause of the inlined form OR the
   clause of the kept form, the premise [down_case] of the induction
   at [is_let_cont]. *)
Definition let_cont_both_down_statement : Prop :=
  forall (starts : run_start -> Prop) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings)
    (Ss : ocaml_state -> switch_readings) (Wks : ocaml_state -> in_work)
    (Us : ocaml_state -> up_readings)
    (Ws : ocaml_state -> rewrite_readings)
    (Is : ocaml_state -> inline_readings) (good : good_type)
    (covered : FlambdaModel.expr -> Prop) (uses_of : uses_of_type)
    (kept : kept_type) (reads : reads_type) (asks : asks_type)
    (answers_of : answers_of_type)
    (answers_ok :
       FlambdaModel.expr -> FlambdaModelExitsSpec.answers -> Prop)
    (asks_up :
       ocaml_state -> SimplifyPort.decl.Upwards_acc.t -> Typing_env.t ->
       SEt -> FlambdaModel.expr -> Prop)
    (acc_ok : ocaml_state -> SimplifyPort.decl.Upwards_acc.t -> Prop),
    let St := record_states starts in
    (* The reading of a continuation held follows the states. *)
    reading_follows St (fun s => cont_of (Xs s)) ->
    (* [use_good] gives [good]. *)
    (forall (tenv : Typing_env.t) (statics : static_env) (valuation : env),
       use_good tenv statics valuation -> good tenv statics valuation) ->
    (* The claim of text and the three keepings. *)
    let_cont_text St ->
    enter_flow_keeps St ->
    lifting_fold_keeps St ->
    lifting_types_keep St ->
    (* [reads] gives its clause; [asks] gives one of the two. *)
    (forall (s : ocaml_state) (expr : FlE) (e_m : FlambdaModel.expr),
       is_let_cont e_m -> reads s expr e_m ->
       let_cont_reads_clause St s expr) ->
    (forall (s : ocaml_state) (dacc : DAt) (tenv : Typing_env.t)
       (metadata_of : Kc -> handler_metadata) (expr : FlE)
       (k_m : continuation) (h_m : continuation_handler)
       (body_m : FlambdaModel.expr),
       asks s dacc tenv metadata_of expr
         (Let_cont_non_recursive k_m h_m body_m) ->
       let_cont_asks_clause St Rs Xs Ss Wks good covered uses_of kept reads
         asks s dacc tenv metadata_of expr k_m h_m body_m
       \/ let_cont_kept_asks_clause St Rs Xs Ss Wks good covered uses_of kept
            reads asks s dacc tenv metadata_of expr k_m h_m body_m) ->
    down_case St Rs Xs Ss Wks Us Ws Is good covered uses_of kept reads asks
      answers_of answers_ok asks_up acc_ok is_let_cont.
