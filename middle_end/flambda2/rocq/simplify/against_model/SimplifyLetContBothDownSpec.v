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

(* The way down of a [Let_cont] that is not recursive, whose handler is
   put at its one use (the inlined form) or kept (the kept form): the case
   [down_case] of the induction over a term (SimplifyExprInductionSpec.v)
   at [is_let_cont], for an [asks] that gives the clause of one form or of
   the other. The proofs are in SimplifyLetContBothDownProofs.v. README.md
   explains the terms the way down, the induction over a term, the states
   of record, the claim of text, [ok] and [stays], and which join and which
   meet are meant.

   [let_cont_down_run_statement] is one run at the inlined form: where
   [simplify_expr] returns, it returns what [down_to_up] returns from a
   later state with [ok], on an accumulator and a simplified expression of
   which [down_post] holds. [let_cont_both_down_statement] is the case,
   from that run and from [let_cont_kept_down_run_statement]. [asks] gives
   one clause or the other because each asks something of the answer of
   the call of the join, where that call returns: the inlined form asks
   that it says "a single inlinable use", the kept form that it does not.

   At the states of record, both statements share these premises with
   [let_cont_down_statement] (SimplifyLetContDownSpec.v): the reading of a
   held continuation is the same at later states; [use_good]
   (SimplifyJoinUseEnvSpec.v) implies [good]; [let_cont_text]; and two
   computations keep the states where they return ([enter_flow_keeps],
   [lifting_fold_keeps]). The second also assumes this of a third
   ([lifting_types_keep], SimplifyLetContToKeptHandlerTraceSpec.v). *)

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
  Num_occurrences Or_unknown Simplified_expr Simplify_common
  Simplify_let_cont_expr.
From SimplifyAgainstModel Require Import SimplifyExprStateLawsSpec
  SimplifyJoinUseEnvSpec SimplifyExprInductionSpec.
From SimplifyAgainstModel Require Import SimplifyLetContToBodyTraceSpec
  SimplifyLetContToHandlerTraceSpec SimplifyLetContToKeptHandlerTraceSpec
  SimplifyLetContToEndTraceSpec SimplifyLetContClausesSpec
  SimplifyLetContKeptClausesSpec SimplifyLetContDownSpec
  SimplifyLetContKeptDownSpec.
(* The modules that name the states are imported last. *)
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
(* 1. One run at the inlined form                                           *)
(* ======================================================================== *)

(* One run at the inlined form: [let_cont_kept_down_run_statement]
   (SimplifyLetContKeptDownSpec.v) with [let_cont_asks_clause]
   (SimplifyLetContClausesSpec.v) in place of the kept clause, the premise
   that [use_good] implies [good], and no [lifting_types_keep]. *)
Definition let_cont_down_run_statement : Prop :=
  forall (starts : run_start -> Prop) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings)
    (Ss : ocaml_state -> switch_readings) (Wks : ocaml_state -> in_work)
    (Us : ocaml_state -> up_readings)
    (Ws : ocaml_state -> rewrite_readings)
    (Is : ocaml_state -> inline_readings) (good : good_type)
    (covered : FlambdaTermLanguage.expr -> Prop) (uses_of : uses_of_type)
    (kept : kept_type) (reads : reads_type) (asks : asks_type)
    (answers_of : answers_of_type)
    (answers_ok :
       FlambdaTermLanguage.expr -> FlambdaModelExitsSpec.answers -> Prop)
    (asks_up :
       ocaml_state -> Simplify.decl.Upwards_acc.t -> Typing_env.t ->
       SEt -> FlambdaTermLanguage.expr -> Prop)
    (acc_ok : ocaml_state -> Simplify.decl.Upwards_acc.t -> Prop),
    let St := record_states starts in
    (* The reading of a held continuation is the same at later states. *)
    reading_follows St (fun s => cont_of (Xs s)) ->
    (* [use_good] implies [good]. *)
    (forall (tenv : Typing_env.t) (statics : static_env) (valuation : env),
       use_good tenv statics valuation -> good tenv statics valuation) ->
    (* The claim of text; two computations keep the states on return. *)
    let_cont_text St ->
    enter_flow_keeps St ->
    lifting_fold_keeps St ->
    forall f : fuel,
      down_below St Rs Xs Ss Wks Us Ws Is good covered uses_of kept reads
        asks answers_of answers_ok asks_up acc_ok f ->
      forall (w : down_world) (dacc : DAt) (expr : FlE)
        (down_to_up : dtu_type) (n : nat) (s : ocaml_state)
        (out : SEt * DAt) (s' : ocaml_state) (k_m : continuation)
        (h_m : continuation_handler) (body_m : FlambdaTermLanguage.expr),
        ok St s ->
        held St s (dacc, expr) ->
        dw_term w = Let_cont_non_recursive k_m h_m body_m ->
        let_cont_reads_clause St s expr ->
        typing_env_fits (dw_tenv w) ->
        (forall k : Kc, uses_of s dacc k (dw_old w k)) ->
        let_cont_asks_clause St Rs Xs Ss Wks good covered uses_of kept reads
          asks s dacc (dw_tenv w) (dw_metadata_of w) expr k_m h_m body_m ->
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
(* 2. The case with the two forms                                           *)
(* ======================================================================== *)

(* At a non-recursive [Let_cont], [reads] must imply [let_cont_reads_clause]
   and [asks] must imply [let_cont_asks_clause] or [let_cont_kept_asks_clause].
   The conclusion is [down_case] at [is_let_cont]. *)
Definition let_cont_both_down_statement : Prop :=
  forall (starts : run_start -> Prop) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings)
    (Ss : ocaml_state -> switch_readings) (Wks : ocaml_state -> in_work)
    (Us : ocaml_state -> up_readings)
    (Ws : ocaml_state -> rewrite_readings)
    (Is : ocaml_state -> inline_readings) (good : good_type)
    (covered : FlambdaTermLanguage.expr -> Prop) (uses_of : uses_of_type)
    (kept : kept_type) (reads : reads_type) (asks : asks_type)
    (answers_of : answers_of_type)
    (answers_ok :
       FlambdaTermLanguage.expr -> FlambdaModelExitsSpec.answers -> Prop)
    (asks_up :
       ocaml_state -> Simplify.decl.Upwards_acc.t -> Typing_env.t ->
       SEt -> FlambdaTermLanguage.expr -> Prop)
    (acc_ok : ocaml_state -> Simplify.decl.Upwards_acc.t -> Prop),
    let St := record_states starts in
    (* The reading of a held continuation is the same at later states. *)
    reading_follows St (fun s => cont_of (Xs s)) ->
    (* [use_good] implies [good]. *)
    (forall (tenv : Typing_env.t) (statics : static_env) (valuation : env),
       use_good tenv statics valuation -> good tenv statics valuation) ->
    (* The claim of text; three computations keep the states on return. *)
    let_cont_text St ->
    enter_flow_keeps St ->
    lifting_fold_keeps St ->
    lifting_types_keep St ->
    (* Both implications concern non-recursive [Let_cont] terms. *)
    (forall (s : ocaml_state) (expr : FlE) (e_m : FlambdaTermLanguage.expr),
       is_let_cont e_m -> reads s expr e_m ->
       let_cont_reads_clause St s expr) ->
    (forall (s : ocaml_state) (dacc : DAt) (tenv : Typing_env.t)
       (metadata_of : Kc -> handler_metadata) (expr : FlE)
       (k_m : continuation) (h_m : continuation_handler)
       (body_m : FlambdaTermLanguage.expr),
       asks s dacc tenv metadata_of expr
         (Let_cont_non_recursive k_m h_m body_m) ->
       let_cont_asks_clause St Rs Xs Ss Wks good covered uses_of kept reads
         asks s dacc tenv metadata_of expr k_m h_m body_m
       \/ let_cont_kept_asks_clause St Rs Xs Ss Wks good covered uses_of kept
            reads asks s dacc tenv metadata_of expr k_m h_m body_m) ->
    down_case St Rs Xs Ss Wks Us Ws Is good covered uses_of kept reads asks
      answers_of answers_ok asks_up acc_ok is_let_cont.
