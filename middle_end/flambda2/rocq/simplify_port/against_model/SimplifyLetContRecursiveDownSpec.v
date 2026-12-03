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

(* THE WAY DOWN OF A RECURSIVE [Let_cont]: THE CASE OF THE INDUCTION
   OVER A TERM (SimplifyExprInductionSpec.v: [down_case] at
   [is_let_cont_recursive]), at the clauses of
   SimplifyLetContRecursiveClausesSpec.v. The statement only; the
   proof is in SimplifyLetContRecursiveDownProofs.v.

   WHAT IS STATED ([let_cont_rec_down_statement]), at the states of
   record. For every [reads] and [asks] that give, at a recursive
   [Let_cont], the two clauses ([let_cont_rec_reads_clause];
   [let_cont_rec_asks_clause], at [asks] itself for the terms
   inside): where [simplify_expr] at every fuel below [f] goes down
   rightly and [rebuild_expr] at every fuel goes up rightly
   ([down_below]), [simplify_expr] at [f] goes down rightly at the
   covered terms that are such a [Let_cont]. (The proof reads the
   first half of that hypothesis only, at the body and at each
   handler that the loop takes.) TO GO DOWN RIGHTLY ([down_at]) is of a
   run that returns: where the run of [simplify_expr] RETURNS [out] at
   [s'], [out] and [s'] are what a run of the [down_to_up] given
   returns, at the same fuel of the run, from a state with [ok] that the
   state at which [simplify_expr] is called stays to (that state or one
   after it), on an accumulator and a simplified expression of which
   [down_post] holds. The statement does not say that [simplify_expr]
   called the [down_to_up], nor how often. NOT SAID: that
   [simplify_expr] returns; anything of a run that raises or is out of
   fuel; anything of the way up.

   WHAT [down_post] SAYS HERE. The variant is the group in which the
   term of each handler that the loop took is the variant that its
   call handed, around the variant of the body. The uses of a
   continuation held at the outer call are those after the body and
   then those after each handler, in the order of the turns, AND
   THEY COVER THE EXITS OF THAT [Let_cont] BY THE CONTINUATION: by
   the model's rule of the way down of a recursive [Let_cont]
   ([let_cont_rec_exits_shown], FlambdaModelExitsSpec.v), whose two
   premises on the group ([code_closed], [entries_admit]) are of the
   clause of [asks].

   WHAT THE CLAUSE OF [asks] TAKES is said in the head of
   SimplifyLetContRecursiveClausesSpec.v: the four conditions that
   select one branch of the text, no use at the outer call, every
   fact of the states along the path, the environment of each
   handler and the entries (CONDITIONS TO BE DISCHARGED), the
   readings of the model, and the data of the [Let_cont].

   THE PREMISES OF THE STATEMENT beside the two clauses:
   - the reading of a continuation held follows the states
     ([reading_follows] of SimplifyExprStateLawsSpec.v, at
     [cont_of]);
   - A CLAIM, ASSUMED ([let_cont_rec_text]): the declared
     [simplify_let_cont] returns as its text, on a recursive
     [Let_cont];
   - A CLAIM, ASSUMED ([create_recursive_answers_constructor] of
     SimplifyLetContRecursiveCallsSpec.v).

   This file follows no file of the compiler: it names functions of
   the Rocq text of Simplify and writes out none of them. *)

From Stdlib Require Import ZArith List.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaValueSpec FlambdaSemanticsSpec FlambdaAlphaSpec FlambdaNominalSpec
  FlambdaBindersSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaBindingTime FlambdaTypingEnv FlambdaTypingEnvSpec
  FlambdaTypingEnvInvariantSpec FlambdaMeetSpec.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.Simplify_expr SimplifyPort.Simplify_let_cont_expr.
From SimplifyPort.decl Require Continuation Downwards_acc Flambda
  Simplified_expr Simplify_common Simplify_let_cont_expr.
From SimplifyPortAgainstModel Require Import SimplifyExprStateLawsSpec
  SimplifyExprInductionSpec SimplifyLetContDownSpec
  SimplifyLetContRecursiveCallsSpec SimplifyLetContRecursiveClausesSpec.
(* The names of the states, last. *)
From SimplifyPortAgainstModel Require Import SimplifyStatesSpec
  SimplifyCodesDecl SimplifyReachedSpec SimplifyTextCallsSpec.
Import ListNotations.

Local Abbreviation DAt := SimplifyPort.decl.Downwards_acc.t.
Local Abbreviation SEt := SimplifyPort.decl.Simplified_expr.t.
Local Abbreviation Kc := SimplifyPort.decl.Continuation.t.
Local Abbreviation FlE := SimplifyPort.decl.Flambda.Expr.t.
Local Abbreviation RLCHt :=
  SimplifyPort.decl.Flambda.Recursive_let_cont_handlers.t.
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

(* A CLAIM, ASSUMED. The declared [simplify_let_cont] returns as its
   text ([returns_as_its_text] of SimplifyLetContDownSpec.v), at the
   simplifier that the text of [simplify_expr] gives it
   ([simplify_expr] at a fuel; Simplify_expr.v, the arm [Let_cont]),
   on a recursive [Let_cont]. *)
Definition let_cont_rec_text (St : states) : Prop :=
  forall (f1 : fuel) (dacc : DAt) (handlers : RLCHt) (down_to_up : dtu_type),
    returns_as_its_text St
      (dacc, SimplifyPort.decl.Flambda.Recursive handlers)
      (SimplifyPort.decl.Simplify_let_cont_expr.simplify_let_cont
         (SimplifyPort.Simplify_expr.simplify_expr f1) dacc
         (SimplifyPort.decl.Flambda.Recursive handlers) down_to_up)
      (SimplifyPort.Simplify_let_cont_expr.simplify_let_cont
         (SimplifyPort.Simplify_expr.simplify_expr f1) dacc
         (SimplifyPort.decl.Flambda.Recursive handlers) down_to_up).

(* ======================================================================== *)
(* 2. The case                                                              *)
(* ======================================================================== *)

(* THE WAY DOWN AT A RECURSIVE [Let_cont], at the states of record:
   for every [reads] and [asks] that give the two clauses at such a
   term, the premise [down_case] of the induction at
   [is_let_cont_recursive]. *)
Definition let_cont_rec_down_statement : Prop :=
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
    (* The two claims. *)
    let_cont_rec_text St ->
    create_recursive_answers_constructor ->
    (* [reads] and [asks] give the two clauses. *)
    (forall (s : ocaml_state) (expr : FlE) (e_m : FlambdaModel.expr),
       is_let_cont_recursive e_m -> reads s expr e_m ->
       let_cont_rec_reads_clause St s expr) ->
    (forall (s : ocaml_state) (dacc : DAt) (tenv : Typing_env.t)
       (metadata_of : Kc -> handler_metadata) (expr : FlE)
       (handlers_m : list (continuation * continuation_handler))
       (body_m : FlambdaModel.expr),
       asks s dacc tenv metadata_of expr
         (Let_cont_recursive handlers_m body_m) ->
       let_cont_rec_asks_clause St Rs Xs Ss Wks good covered uses_of kept
         reads asks s dacc tenv metadata_of expr handlers_m body_m) ->
    down_case St Rs Xs Ss Wks Us Ws Is good covered uses_of kept reads asks
      answers_of answers_ok asks_up acc_ok is_let_cont_recursive.
