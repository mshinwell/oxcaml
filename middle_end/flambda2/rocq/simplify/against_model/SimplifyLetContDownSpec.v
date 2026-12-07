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

(* The statement here, proved in SimplifyLetContDownProofs.v, is the case of
   the induction over a term for the way down of a [Let_cont] that is not
   recursive: [down_case] at [is_let_cont]. README.md explains the terms
   reading, states of record, way down and induction over a term.

   [let_cont_down_statement] is stated at the states of record, for every
   [reads] and [asks] that give, at a [Let_cont] that is not recursive, the
   clauses [let_cont_reads_clause] and [let_cont_asks_clause], which the
   head comment of SimplifyLetContClausesSpec.v describes. It concludes that
   if [down_below] holds at a fuel [f] (the way down of [simplify_expr] at
   every smaller fuel and the way up of [rebuild_expr] at every fuel), then
   [down_at] holds of [simplify_expr] at [f] for the covered terms that are
   such a [Let_cont]. By [down_at], if [ok] and [down_pre] hold at the start
   and [simplify_expr] returns, the [down_to_up] that it is given has a run
   at the same fuel with the same answer and final state. That run starts
   from a state that has [ok] and comes after the start of [simplify_expr],
   on an accumulator and a simplified expression of which [down_post] holds.

   Beside the two clauses, the statement assumes that the reading of a held
   continuation is the same at later states ([reading_follows]), that
   [use_good] implies [good], and the claim [let_cont_text] below. It also
   assumes, by [enter_flow_keeps] and [lifting_fold_keeps]
   (SimplifyLetContToHandlerTraceSpec.v), that two calls keep the states
   where they return ([returns_keep]). Each of these calls is given a
   function, and the list of record has no entry for it. *)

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
  SimplifyLetContToHandlerTraceSpec SimplifyLetContToEndTraceSpec
  SimplifyLetContClausesSpec.
(* The modules of the states are imported last. *)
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
(* 1. The claim of text                                                     *)
(* ======================================================================== *)

(* The declared computation [m] returns as its text [text]: from a state
   with [ok] that holds [x], wherever [m] returns at a fuel, [text] returns
   the same answer and state at that fuel. *)
Definition returns_as_its_text (St : states) {X A : Type} {CX : dcoded X}
    (x : X) (m text : M A) : Prop :=
  forall (n : nat) (s : ocaml_state) (a : A) (s' : ocaml_state),
    ok St s -> held St s x -> run m n s = Returned a s' ->
    run text n s = Returned a s'.

(* On a [Let_cont] that is not recursive, the declared [simplify_let_cont]
   returns as its text when both take [simplify_expr] at the same fuel as
   their simplifier (Simplify_expr.v, the arm [Let_cont]). *)
Definition let_cont_text (St : states) : Prop :=
  forall (f1 : fuel) (dacc : DAt) (handler : NRHt) (occurrences : OCCt)
    (traps can_be_lifted : bool) (down_to_up : dtu_type),
    returns_as_its_text St
      (dacc, lc_term handler occurrences traps can_be_lifted)
      (Simplify.decl.Simplify_let_cont_expr.simplify_let_cont
         (Simplify.Simplify_expr.simplify_expr f1) dacc
         (lc_term handler occurrences traps can_be_lifted) down_to_up)
      (Simplify.Simplify_let_cont_expr.simplify_let_cont
         (Simplify.Simplify_expr.simplify_expr f1) dacc
         (lc_term handler occurrences traps can_be_lifted) down_to_up).

(* ======================================================================== *)
(* 2. The case                                                              *)
(* ======================================================================== *)

(* The premise [down_case] of the induction at [is_let_cont], at the states
   of record, for every [reads] and [asks] that give the two clauses at a
   [Let_cont] that is not recursive. *)
Definition let_cont_down_statement : Prop :=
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
    (* The claim [let_cont_text] and the two claims on calls. *)
    let_cont_text St ->
    enter_flow_keeps St ->
    lifting_fold_keeps St ->
    (* [reads] and [asks] give the two clauses. *)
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
         asks s dacc tenv metadata_of expr k_m h_m body_m) ->
    down_case St Rs Xs Ss Wks Us Ws Is good covered uses_of kept reads asks
      answers_of answers_ok asks_up acc_ok is_let_cont.
