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

(* This file states the case of the induction over a term for the way down
   of a recursive [Let_cont] ([down_case] at [is_let_cont_recursive]), under
   the clauses of SimplifyLetContRecursiveClausesSpec.v. The proof is in
   SimplifyLetContRecursiveDownProofs.v. README.md explains the terms
   induction over a term, way down, states of record and [ok].

   [let_cont_rec_down_statement]: at the states of record, let [reads] and
   [asks] give [let_cont_rec_reads_clause] and [let_cont_rec_asks_clause] at
   every recursive [Let_cont]. If [down_at] holds of [simplify_expr] at every
   fuel below [f] and [up_at] of [rebuild_expr] at every fuel ([down_below]),
   then [down_at] holds of [simplify_expr] at [f] at covered recursive
   [Let_cont]s. That is: if [ok] and [down_pre] hold at entry and the run
   returns, some run of [down_to_up] at the same fuel returns the same answer
   and final state. It starts in a later state with [ok], on an accumulator
   and a simplified expression that satisfy [down_post].

   In the proof, for each continuation held at entry, the uses from the body
   and from the handlers that the loop visits cover the exits by that
   continuation of a variant of the recursive [Let_cont]
   ([let_cont_rec_exits_shown_statement], FlambdaModelExitsSpec.v).

   The theorem also assumes [reading_follows] (SimplifyExprStateLawsSpec.v)
   for the reading of held continuations, and two unproved claims:
   [let_cont_rec_text] below and [create_recursive_answers_constructor]
   (SimplifyLetContRecursiveCallsSpec.v). *)

From Stdlib Require Import ZArith List.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaValueSpec FlambdaSemanticsSpec FlambdaAlphaSpec FlambdaNominalSpec
  FlambdaBindersSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaBindingTime FlambdaTypingEnv FlambdaTypingEnvSpec
  FlambdaTypingEnvInvariantSpec FlambdaMeetSpec.
From Simplify Require Import Port_monad Kit_laws.
Require Simplify.Simplify_expr Simplify.Simplify_let_cont_expr.
From Simplify.decl Require Continuation Downwards_acc Flambda
  Simplified_expr Simplify_common Simplify_let_cont_expr.
From SimplifyAgainstModel Require Import SimplifyExprStateLawsSpec
  SimplifyExprInductionSpec SimplifyLetContDownSpec
  SimplifyLetContRecursiveCallsSpec SimplifyLetContRecursiveClausesSpec.
(* These modules of the states are imported last. *)
From SimplifyAgainstModel Require Import SimplifyStatesSpec
  SimplifyCodesDecl SimplifyReachedSpec SimplifyTextCallsSpec.
Import ListNotations.

Local Abbreviation DAt := Simplify.decl.Downwards_acc.t.
Local Abbreviation SEt := Simplify.decl.Simplified_expr.t.
Local Abbreviation Kc := Simplify.decl.Continuation.t.
Local Abbreviation FlE := Simplify.decl.Flambda.Expr.t.
Local Abbreviation RLCHt :=
  Simplify.decl.Flambda.Recursive_let_cont_handlers.t.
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
(* 1. The claim of text                                                     *)
(* ======================================================================== *)

(* In the [Let_cont] arm of Simplify_expr.v, take a state with [ok] holding
   the accumulator and recursive group. If the declared [simplify_let_cont]
   returns, its text returns the same answer and state at the same fuel. *)
Definition let_cont_rec_text (St : states) : Prop :=
  forall (f1 : fuel) (dacc : DAt) (handlers : RLCHt) (down_to_up : dtu_type),
    returns_as_its_text St
      (dacc, Simplify.decl.Flambda.Recursive handlers)
      (Simplify.decl.Simplify_let_cont_expr.simplify_let_cont
         (Simplify.Simplify_expr.simplify_expr f1) dacc
         (Simplify.decl.Flambda.Recursive handlers) down_to_up)
      (Simplify.Simplify_let_cont_expr.simplify_let_cont
         (Simplify.Simplify_expr.simplify_expr f1) dacc
         (Simplify.decl.Flambda.Recursive handlers) down_to_up).

(* ======================================================================== *)
(* 2. The case                                                              *)
(* ======================================================================== *)

(* At the states of record, for all [reads] and [asks] that give the two
   clauses at a recursive [Let_cont], the premise [down_case] of the
   induction holds at [is_let_cont_recursive]. *)
Definition let_cont_rec_down_statement : Prop :=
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
    (* The reading of a held continuation follows the states. *)
    reading_follows St (fun s => cont_of (Xs s)) ->
    (* The two claims. *)
    let_cont_rec_text St ->
    create_recursive_answers_constructor ->
    (* [reads] and [asks] give the two clauses. *)
    (forall (s : ocaml_state) (expr : FlE) (e_m : FlambdaTermLanguage.expr),
       is_let_cont_recursive e_m -> reads s expr e_m ->
       let_cont_rec_reads_clause St s expr) ->
    (forall (s : ocaml_state) (dacc : DAt) (tenv : Typing_env.t)
       (metadata_of : Kc -> handler_metadata) (expr : FlE)
       (handlers_m : list (continuation * continuation_handler))
       (body_m : FlambdaTermLanguage.expr),
       asks s dacc tenv metadata_of expr
         (Let_cont_recursive handlers_m body_m) ->
       let_cont_rec_asks_clause St Rs Xs Ss Wks good covered uses_of kept
         reads asks s dacc tenv metadata_of expr handlers_m body_m) ->
    down_case St Rs Xs Ss Wks Us Ws Is good covered uses_of kept reads asks
      answers_of answers_ok asks_up acc_ok is_let_cont_recursive.
