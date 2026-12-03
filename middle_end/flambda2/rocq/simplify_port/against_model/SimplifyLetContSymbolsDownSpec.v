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
   IS SIMPLIFIED UNDER THE ENVIRONMENT OF ITS ONE INLINABLE USE, WITH
   THE SYMBOLS OF THE CONSTANTS LIFTED AFTER THE FORK: ONE RUN, at
   the clause of SimplifyLetContSymbolsClausesSpec.v. The statement
   only; the proof is in SimplifyLetContSymbolsDownProofs.v.

   WHAT IS STATED, at the states of record
   ([let_cont_symbols_down_run_statement]): the statement of one run
   of this form ([let_cont_down_run_statement],
   SimplifyLetContBothDownSpec.v), word for word, with the clause
   [let_cont_symbols_asks_clause] in the place of
   [let_cont_asks_clause]. Its premises are those of that statement:
   the reading of a continuation held follows the states; [use_good]
   gives [good]; the claim of text [let_cont_text]
   (SimplifyLetContDownSpec.v); the two assumed keepings of the
   second trace; the hypothesis of the induction below the fuel.
   NOT SAID: that [simplify_expr] returns; anything of a run that
   raises or is out of fuel.

   NO CASE OF THE INDUCTION IS STATED HERE. The premise [down_case]
   at [is_let_cont], for a choice that has this clause among its
   arms, is to be made of this run and of the runs of the other
   arms, as [let_cont_both_down_statement] of
   SimplifyLetContBothDownSpec.v is made of two.

   REACH IS NOT GAINED BY THIS FILE: what the clause asks of the
   environment of the handler is shown of no run (the head of
   SimplifyLetContSymbolsClausesSpec.v).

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
  SimplifyLetContToHandlerTraceSpec SimplifyLetContToEndTraceSpec
  SimplifyLetContClausesSpec SimplifyLetContDownSpec
  SimplifyLetContSymbolsClausesSpec.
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

(* ONE RUN OF THE WAY DOWN AT A [Let_cont] WHOSE HANDLER IS PUT AT ITS
   ONE USE, WITH THE SYMBOLS, at the states of record:
   [let_cont_down_run_statement] of SimplifyLetContBothDownSpec.v,
   word for word, with the clause [let_cont_symbols_asks_clause] of
   SimplifyLetContSymbolsClausesSpec.v in the place of
   [let_cont_asks_clause]. *)
Definition let_cont_symbols_down_run_statement : Prop :=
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
        let_cont_symbols_asks_clause St Rs Xs Ss Wks good covered uses_of
          kept reads asks s dacc (dw_tenv w) (dw_metadata_of w) expr k_m h_m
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
