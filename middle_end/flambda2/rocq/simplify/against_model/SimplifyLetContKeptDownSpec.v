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

(* THE WAY DOWN OF A [Let_cont] THAT IS NOT RECURSIVE AND WHOSE HANDLER
   IS KEPT: THE CASE OF THE INDUCTION OVER A TERM
   (SimplifyExprInductionSpec.v: [down_case] at [is_let_cont]), at
   the clause of SimplifyLetContKeptClausesSpec.v. The statements
   only; the proofs are in SimplifyLetContKeptDownProofs.v.

   WHAT IS STATED, at the states of record.
   1. ONE RUN ([let_cont_kept_down_run_statement]). Where
      [simplify_expr] at every fuel below [f] goes down rightly and
      [rebuild_expr] at every fuel goes up rightly ([down_below]; the
      proof reads the first half only, at the body and at the
      handler): of a run of [simplify_expr] at [f] that returns, on a
      term that is such a [Let_cont], at a call of which the clause of
      [reads] and the clause of [asks] of the kept form hold: where the
      run of [simplify_expr] RETURNS [out] at [s'], [out] and [s'] are
      what a run of the [down_to_up] given returns, at the same fuel of
      the run, from a state with [ok] that the state at which
      [simplify_expr] is called stays to (that state or one after it),
      on an accumulator and a simplified expression of which [down_post]
      holds. The statement does not say that [simplify_expr] called the
      [down_to_up], nor how often.
   2. THE PREMISE [down_case] OF THE INDUCTION AT [is_let_cont]
      ([let_cont_kept_down_statement]): for every [reads] and [asks]
      that give the two clauses at EVERY [Let_cont] that is not
      recursive. From 1.
   NOT SAID: that [simplify_expr] returns; anything of a run that
   raises or is out of fuel; anything of the recursive [Let_cont] or
   of the way up (the way up of the kept form is
   SimplifyLetContKeptUpSpec.v).

   THE ONE CHOICE (SimplifyExprCorrectSpec.v) ASKS THE KEPT CLAUSE OR
   THE OTHER: 2 is the case of a choice whose every [Let_cont] that is not
   recursive asks the kept clause. For a choice whose [asks] gives
   one of the two clauses, the case is in
   SimplifyLetContBothDownSpec.v, from 1.

   HOW THE EXITS OF THE [Let_cont] ARE HAD: by the model's rule of
   the way down of a [Let_cont] ([let_cont_exits_shown],
   FlambdaModelExitsSpec.v), at the property with a list of outer
   places kept. That rule takes [exits_admit] of the body's exits by
   the continuation of the [Let_cont] at the environment of the
   handler. THE CLAUSE ASKS IT; NOTHING HERE SHOWS IT (the head of
   SimplifyLetContKeptClausesSpec.v, "the environment of the
   handler").

   THE PREMISES OF THE STATEMENTS beside the clauses:
   - the reading of a continuation held follows the states
     ([reading_follows] of SimplifyExprStateLawsSpec.v, at
     [cont_of]);
   - A CLAIM, ASSUMED ([let_cont_text] of SimplifyLetContDownSpec.v):
     the declared [simplify_let_cont] returns as its text;
   - THREE KEEPINGS, ASSUMED ([enter_flow_keeps],
     [lifting_fold_keeps] of SimplifyLetContToHandlerTraceSpec.v;
     [lifting_types_keep] of
     SimplifyLetContToKeptHandlerTraceSpec.v): of two calls that are
     given a function and of one function of the text that is taken
     whole, which the list of record has no entry for here.
   THAT [use_good] GIVES [good] IS NO PREMISE HERE (the case of the
   other form has it, for the environment made of the one use).

   This file follows no file of the compiler: it names functions of
   the Rocq text of Simplify and writes out none of them. *)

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
  SimplifyLetContKeptClausesSpec SimplifyLetContDownSpec.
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
(* 1. One run                                                               *)
(* ======================================================================== *)

(* ONE RUN OF THE WAY DOWN AT A [Let_cont] THAT IS NOT RECURSIVE AND
   WHOSE HANDLER IS KEPT, at the states of record. Where
   [simplify_expr] at every fuel below [f] goes down rightly
   ([down_below]; its first half only is read): a run of
   [simplify_expr] at [f] that returns, from a state with [ok] that
   holds the accumulator and the expression, on a term that is such
   a [Let_cont], where the two clauses hold of that call (the clause
   of [reads]; the clause of [asks] of the kept form, at [asks]
   itself for the terms inside), the environment fits and the uses
   before are those recorded: where the run of [simplify_expr] RETURNS
   [out] at [s'], [out] and [s'] are what a run of the [down_to_up]
   given returns, at the same fuel of the run, from a state with [ok]
   that the state at which [simplify_expr] is called stays to (that
   state or one after it), on an accumulator and a simplified expression
   of which [down_post] holds. The statement does not say that
   [simplify_expr] called the [down_to_up], nor how often. *)
Definition let_cont_kept_down_run_statement : Prop :=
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
    (* The claim of text and the three keepings. *)
    let_cont_text St ->
    enter_flow_keeps St ->
    lifting_fold_keeps St ->
    lifting_types_keep St ->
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
        let_cont_kept_asks_clause St Rs Xs Ss Wks good covered uses_of kept
          reads asks s dacc (dw_tenv w) (dw_metadata_of w) expr k_m h_m
          body_m ->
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
(* 2. The case                                                              *)
(* ======================================================================== *)

(* THE WAY DOWN AT A [Let_cont] THAT IS NOT RECURSIVE AND WHOSE HANDLER
   IS KEPT, at the states of record: for every [reads] and [asks]
   that give the two clauses at such a term, the premise [down_case]
   of the induction at [is_let_cont]. *)
Definition let_cont_kept_down_statement : Prop :=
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
    (* The claim of text and the three keepings. *)
    let_cont_text St ->
    enter_flow_keeps St ->
    lifting_fold_keeps St ->
    lifting_types_keep St ->
    (* [reads] and [asks] give the two clauses. *)
    (forall (s : ocaml_state) (expr : FlE) (e_m : FlambdaModel.expr),
       is_let_cont e_m -> reads s expr e_m ->
       let_cont_reads_clause St s expr) ->
    (forall (s : ocaml_state) (dacc : DAt) (tenv : Typing_env.t)
       (metadata_of : Kc -> handler_metadata) (expr : FlE)
       (k_m : continuation) (h_m : continuation_handler)
       (body_m : FlambdaModel.expr),
       asks s dacc tenv metadata_of expr
         (Let_cont_non_recursive k_m h_m body_m) ->
       let_cont_kept_asks_clause St Rs Xs Ss Wks good covered uses_of kept
         reads asks s dacc tenv metadata_of expr k_m h_m body_m) ->
    down_case St Rs Xs Ss Wks Us Ws Is good covered uses_of kept reads asks
      answers_of answers_ok asks_up acc_ok is_let_cont.
