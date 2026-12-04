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

(* The statements here, proved in SimplifyLetContKeptDownProofs.v, are about
   [simplify_expr] at a [Let_cont] that is not recursive and whose handler is
   kept, under the clauses [let_cont_reads_clause]
   (SimplifyLetContClausesSpec.v) and [let_cont_kept_asks_clause]
   (SimplifyLetContKeptClausesSpec.v). Both are stated at the states of record
   ([record_states], SimplifyTextCallsSpec.v), which the calls of the list of
   record reach from the starts of Simplify. README.md explains the terms
   reading, declared function and Rocq text of Simplify.
   - [let_cont_kept_down_run_statement]: under its premises, if [simplify_expr]
     on such a term returns, a run of the [down_to_up] given at the same run
     fuel returns the same value and final state, from the starting state or
     one after it, on values of which [down_post] holds.
   - [let_cont_kept_down_statement], proved from the first: [down_case] at
     [is_let_cont] (SimplifyExprInductionSpec.v) for every [reads] and [asks]
     that give the two clauses at each [Let_cont] that is not recursive.
   SimplifyLetContBothDownSpec.v also admits the clause of an inlined handler.
   Both statements assume [reading_follows] at [cont_of] and four unproved
   claims. One is that the declared [simplify_let_cont] returns as its Rocq text
   ([let_cont_text], SimplifyLetContDownSpec.v).
   The other three assume [returns_keep]:
   if a computation returns from a state with [ok] that holds its inputs,
   its final state is that state or one after it, has [ok], and holds both
   the answer and everything held initially. The three claims are
   [enter_flow_keeps] and [lifting_fold_keeps] in
   SimplifyLetContToHandlerTraceSpec.v, [lifting_types_keep] in
   SimplifyLetContToKeptHandlerTraceSpec.v. This file follows no file of the
   compiler. *)

From Stdlib Require Import ZArith List.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaValueSpec FlambdaSemanticsSpec FlambdaAlphaSpec FlambdaNominalSpec
  FlambdaBindersSpec FlambdaSubkindSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaBindingTime FlambdaTypingEnv FlambdaTypingEnvSpec
  FlambdaTypingEnvInvariantSpec FlambdaMeetSpec.
From Simplify Require Import Port_monad Kit_laws.
Require Simplify.Simplify_expr Simplify.Simplify_let_cont_expr.
From Simplify.decl Require Continuation Downwards_acc Flambda
  Num_occurrences Or_unknown Simplified_expr Simplify_common
  Simplify_let_cont_expr.
From SimplifyAgainstModel Require Import SimplifyExprStateLawsSpec
  SimplifyJoinUseEnvSpec SimplifyExprInductionSpec.
From SimplifyAgainstModel Require Import SimplifyLetContToBodyTraceSpec
  SimplifyLetContToHandlerTraceSpec SimplifyLetContToKeptHandlerTraceSpec
  SimplifyLetContToEndTraceSpec SimplifyLetContClausesSpec
  SimplifyLetContKeptClausesSpec SimplifyLetContDownSpec.
(* The modules that define the states are imported last. *)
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
  (ocaml_state -> FlE -> FlambdaModel.expr -> Prop).
Local Abbreviation asks_type :=
  (ocaml_state -> DAt -> Typing_env.t -> (Kc -> handler_metadata) -> FlE ->
   FlambdaModel.expr -> Prop).

(* ======================================================================== *)
(* 1. One run                                                               *)
(* ======================================================================== *)

(* Under the premises below, if [simplify_expr] at [f] returns with run fuel
   [n], some run of [down_to_up] with fuel [n] returns the same value and
   final state. It starts at [s] or a state after it, on values of which
   [down_post] holds. *)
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
       ocaml_state -> Simplify.decl.Upwards_acc.t -> Typing_env.t ->
       SEt -> FlambdaModel.expr -> Prop)
    (acc_ok : ocaml_state -> Simplify.decl.Upwards_acc.t -> Prop),
    let St := record_states starts in
    (* The reading of a held continuation stays the same at later states. *)
    reading_follows St (fun s => cont_of (Xs s)) ->
    (* These premises are the four unproved claims. *)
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
        run (Simplify.Simplify_expr.simplify_expr f dacc expr down_to_up)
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

(* The case [down_case] at [is_let_cont], for every [reads] and [asks] that
   give the two clauses at every [Let_cont] that is not recursive. *)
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
       ocaml_state -> Simplify.decl.Upwards_acc.t -> Typing_env.t ->
       SEt -> FlambdaModel.expr -> Prop)
    (acc_ok : ocaml_state -> Simplify.decl.Upwards_acc.t -> Prop),
    let St := record_states starts in
    (* The reading of a held continuation stays the same at later states. *)
    reading_follows St (fun s => cont_of (Xs s)) ->
    (* These premises are the four unproved claims. *)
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
