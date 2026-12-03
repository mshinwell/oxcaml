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

(* THE WAY DOWN OF A [Let_cont] THAT IS NOT RECURSIVE: THE CASE OF THE
   INDUCTION OVER A TERM (SimplifyExprInductionSpec.v: [down_case] at
   [is_let_cont]), at the clauses of SimplifyLetContClausesSpec.v.
   The statement only; the proof is in SimplifyLetContDownProofs.v.

   WHAT IS STATED ([let_cont_down_statement]), at the states of
   record. For every [reads] and [asks] that give, at a [Let_cont]
   that is not recursive, the two clauses ([let_cont_reads_clause];
   [let_cont_asks_clause], at [asks] itself for the terms inside):
   where [simplify_expr] at every fuel below [f] goes down rightly
   and [rebuild_expr] at every fuel goes up rightly ([down_below]),
   [simplify_expr] at [f] goes down rightly at the covered terms
   that are such a [Let_cont]. (The proof reads the first half of
   that hypothesis only, at the body and at the handler.) TO GO DOWN
   RIGHTLY ([down_at]) is of a run that returns: where the run of
   [simplify_expr] RETURNS [out] at [s'], [out] and [s'] are what a run
   of the [down_to_up] given returns, at the same fuel of the run, from
   a state with [ok] that the state at which [simplify_expr] is called
   stays to (that state or one after it), on an accumulator and a
   simplified expression of which [down_post] holds. The statement does
   not say that [simplify_expr] called the [down_to_up], nor how often.
   NOT SAID: that [simplify_expr] returns; anything of a run that raises
   or is out of fuel; anything of the recursive [Let_cont] or of the way
   up.

   WHAT THE CLAUSE OF [asks] TAKES is said in the head of
   SimplifyLetContClausesSpec.v: the conditions that select one
   branch of the text (one use of the continuation, at which the
   handler is put), the readings of the model along the path, and
   THE ENVIRONMENT OF THE HANDLER, A CONDITION TO BE DISCHARGED (the
   conclusion of the theorem of [compute_handler_env] at one
   inlinable use, which is not applied here).

   THE PREMISES OF THE STATEMENT beside the two clauses:
   - the reading of a continuation held follows the states
     ([reading_follows] of SimplifyExprStateLawsSpec.v, at
     [cont_of]);
   - [use_good] gives [good];
   - A CLAIM, ASSUMED ([let_cont_text]): the declared
     [simplify_let_cont] returns as its text;
   - TWO KEEPINGS, ASSUMED ([enter_flow_keeps], [lifting_fold_keeps]
     of SimplifyLetContToHandlerTraceSpec.v): of two calls that are
     given a function, which the list of record has no entry for
     here.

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
  SimplifyLetContClausesSpec.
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
(* 1. The claim of text                                                     *)
(* ======================================================================== *)

(* A DECLARED COMPUTATION RETURNS AS A TEXT: from a state with [ok]
   that holds [x], where the declared computation returns, the text
   returns the same answer at the same state, at the same fuel. One
   way, of a return. *)
Definition returns_as_its_text (St : states) {X A : Type} {CX : dcoded X}
    (x : X) (m text : M A) : Prop :=
  forall (n : nat) (s : ocaml_state) (a : A) (s' : ocaml_state),
    ok St s -> held St s x -> run m n s = Returned a s' ->
    run text n s = Returned a s'.

(* A CLAIM, ASSUMED. The declared [simplify_let_cont] returns as its
   text, at the simplifier that the text of [simplify_expr] gives it
   ([simplify_expr] at a fuel; Simplify_expr.v, the arm [Let_cont]),
   on a [Let_cont] that is not recursive. *)
Definition let_cont_text (St : states) : Prop :=
  forall (f1 : fuel) (dacc : DAt) (handler : NRHt) (occurrences : OCCt)
    (traps can_be_lifted : bool) (down_to_up : dtu_type),
    returns_as_its_text St
      (dacc, lc_term handler occurrences traps can_be_lifted)
      (SimplifyPort.decl.Simplify_let_cont_expr.simplify_let_cont
         (SimplifyPort.Simplify_expr.simplify_expr f1) dacc
         (lc_term handler occurrences traps can_be_lifted) down_to_up)
      (SimplifyPort.Simplify_let_cont_expr.simplify_let_cont
         (SimplifyPort.Simplify_expr.simplify_expr f1) dacc
         (lc_term handler occurrences traps can_be_lifted) down_to_up).

(* ======================================================================== *)
(* 2. The case                                                              *)
(* ======================================================================== *)

(* THE WAY DOWN AT A [Let_cont] THAT IS NOT RECURSIVE, at the states of
   record: for every [reads] and [asks] that give the two clauses at
   such a term, the premise [down_case] of the induction at
   [is_let_cont]. *)
Definition let_cont_down_statement : Prop :=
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
       let_cont_asks_clause St Rs Xs Ss Wks good covered uses_of kept reads
         asks s dacc tenv metadata_of expr k_m h_m body_m) ->
    down_case St Rs Xs Ss Wks Us Ws Is good covered uses_of kept reads asks
      answers_of answers_ok asks_up acc_ok is_let_cont.
