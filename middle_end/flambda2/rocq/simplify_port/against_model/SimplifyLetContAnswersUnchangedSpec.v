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

(* THE RELATION OF AN ACCUMULATOR AND THE ANSWERS FOR THE ONE CHOICE OF
   THE INDUCTION OVER A TERM, WITH THE CASE OF A REWRITE THAT CHANGES
   NOTHING. A definition and one statement; the proof is in
   SimplifyLetContAnswersUnchangedProofs.v.

   WHY. The relation of the choice ([answers_related] of
   SimplifyLetContUpClausesSpec.v) takes the landed [uacc_relates],
   which says nothing of a continuation that has a rewrite with extra
   parameters, all unused (SimplifyExprRewriteUnchangedSpec.v says why
   the text treats such a continuation as one with no rewrite). The
   way up of a kept [Apply] needs the relation to say there what it
   says where the continuation stays.

   THE DEFINITION ([answers_related_unchanged]) is [answers_related]
   with [uacc_relates_unchanged] of SimplifyExprRewriteUnchangedSpec.v
   (the landed relation AND its case of a continuation that stays
   unchanged) in the place of [uacc_relates], FOR THE SAME MAP OF THE
   HANDLERS; what an inlinable entry owes is as it was. No landed
   definition changes.

   THE STATEMENT ([answers_related_unchanged_gives_statement]): the new
   relation gives [answers_related]. So a case of the way up that
   takes [answers_related] of the accumulator given may take the new
   relation.

   WHAT IS NOT HERE. NOTHING GIVES THE NEW RELATION OF AN ACCUMULATOR
   OF A RUN. The clauses of the way up of a [Let_cont] ask the relation
   of the choice at the accumulators inside (a condition to be
   discharged); who discharges them owes the new case too. The way up
   of a [Let_cont] whose continuation is kept is not written.

   This file follows no file of the compiler: it names predicates of
   these proofs and no function of the Rocq text of Simplify. *)

From Stdlib Require Import ZArith List.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaValueSpec FlambdaSemanticsSpec FlambdaBindersSpec.
From OxCamlFlambda2Types Require Import FlambdaTypingEnv.
From SimplifyPort Require Import Port_monad Kit_laws.
From SimplifyPort.decl Require Continuation Upwards_acc.
From SimplifyPortAgainstModel Require Import FlambdaModelExitsSpec.
From SimplifyPortAgainstModel Require Import SimplifyExprInductionSpec
  SimplifyLetContUpClausesSpec SimplifyExprRewriteUnchangedSpec.
(* The names of the states, last. *)
From SimplifyPortAgainstModel Require Import SimplifyStatesSpec
  SimplifyCodesDecl SimplifyReachedSpec SimplifyTextCallsSpec.
Import ListNotations.

Local Abbreviation UAt := SimplifyPort.decl.Upwards_acc.t.
Local Abbreviation Kc := SimplifyPort.decl.Continuation.t.

(* THE ACCUMULATOR IS RELATED TO THE ANSWERS, ALSO WHERE A REWRITE
   CHANGES NOTHING, AND EACH INLINABLE ENTRY HAS WHAT THE WAY UP OF ITS
   APPLICATION TAKES: [answers_related], with
   [uacc_relates_unchanged] for the same map [handler_of]. *)
Definition answers_related_unchanged (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings) (Us : ocaml_state -> up_readings)
    (Ws : ocaml_state -> rewrite_readings)
    (Is : ocaml_state -> inline_readings) (good : good_type)
    (s : ocaml_state) (uacc : UAt) (tenv : Typing_env.t) (after : answers)
    : Prop :=
  exists handler_of : Kc -> continuation_handler,
    uacc_relates_unchanged (Rs s) (Xs s) (Us s) (Ws s) (Is s) handler_of
      uacc after
    /\ forall (k : Kc) (kept_params : list variable)
         (kept_kinds : list flambda_kind) (handler' : FlambdaModel.expr),
         inlined_to (Xs s) (Us s) (Is s) uacc k kept_params kept_kinds
           handler' ->
         exists (target tenv_use : Typing_env.t) (args : list simple),
           application_starts good good (handler_params (handler_of k))
             (handler_metadata_of (handler_of k)) tenv_use args target
           /\ answers_stable (handler_params (handler_of k)) after
           /\ rebuilt_under good target after (handler_body (handler_of k))
                handler'.

(* THE NEW RELATION GIVES THE RELATION OF THE CHOICE. *)
Definition answers_related_unchanged_gives_statement : Prop :=
  forall (Rs : ocaml_state -> readings) (Xs : ocaml_state -> expr_readings)
    (Us : ocaml_state -> up_readings) (Ws : ocaml_state -> rewrite_readings)
    (Is : ocaml_state -> inline_readings) (good : good_type)
    (s : ocaml_state) (uacc : UAt) (tenv : Typing_env.t) (after : answers),
    answers_related_unchanged Rs Xs Us Ws Is good s uacc tenv after ->
    answers_related Rs Xs Us Ws Is good s uacc tenv after.
