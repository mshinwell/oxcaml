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

(* This file defines [answers_related_unchanged], a variant of the relation
   [answers_related] (SimplifyLetContUpClausesSpec.v) of an upwards
   accumulator and the answers that the choice of the induction over a term
   uses. The answers ([answers], FlambdaModelExitsSpec.v) say what the
   rebuilt term may do where the term leaves. The file names no function of
   the Rocq text of Simplify and follows no file of the compiler. README.md
   explains the terms the choice, the induction over a term, the way up and
   the Rocq text of Simplify. The proof is in
   SimplifyLetContAnswersUnchangedProofs.v.

   The way up of a kept [Apply] uses the stronger relation for a return
   continuation with no shortcut and a rewrite that marks every original
   parameter used and every extra parameter unused. For such a rewrite,
   [rewrite_fixed_arity_continuation0] (Expr_builder.v) checks the arity
   before it takes the branch for no rewrite.

   [uacc_relates_unchanged] includes [uacc_relates]. If the continuation
   has no shortcut, has such a rewrite and its entry is non-inlinable or
   marks a return or exception continuation, the answers obey the same
   rule as for a continuation that stays: if its handler accepts the exit
   values, they permit only the same exit world; otherwise they permit
   every ending. Both relations use the same map of handlers, and the
   condition on inlinable entries is the same as in [answers_related].
   [answers_related_unchanged_gives_statement] says that
   [answers_related_unchanged] implies [answers_related]. *)

From Stdlib Require Import ZArith List.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaValueSpec FlambdaSemanticsSpec FlambdaBindersSpec.
From OxCamlFlambda2Types Require Import FlambdaTypingEnv.
From Simplify Require Import Port_monad Kit_laws.
From Simplify.decl Require Continuation Upwards_acc.
From SimplifyAgainstModel Require Import FlambdaModelExitsSpec.
From SimplifyAgainstModel Require Import SimplifyExprInductionSpec
  SimplifyLetContUpClausesSpec SimplifyExprRewriteUnchangedSpec.
(* The names of the states come last. *)
From SimplifyAgainstModel Require Import SimplifyStatesSpec
  SimplifyCodesDecl SimplifyReachedSpec SimplifyTextCallsSpec.
Import ListNotations.

Local Abbreviation UAt := Simplify.decl.Upwards_acc.t.
Local Abbreviation Kc := Simplify.decl.Continuation.t.

(* This is [answers_related] with [uacc_relates_unchanged] in the place of
   [uacc_relates], for the same map [handler_of]. No statement of this folder
   gives this relation of the upwards accumulator of a run of the compiler. *)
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
         (kept_kinds : list flambda_kind) (handler' : FlambdaTermLanguage.expr),
         inlined_to (Xs s) (Us s) (Is s) uacc k kept_params kept_kinds
           handler' ->
         exists (target tenv_use : Typing_env.t) (args : list simple),
           application_starts good good (handler_params (handler_of k))
             (handler_metadata_of (handler_of k)) tenv_use args target
           /\ answers_stable (handler_params (handler_of k)) after
           /\ rebuilt_under good target after (handler_body (handler_of k))
                handler'.

(* The new relation gives [answers_related]. *)
Definition answers_related_unchanged_gives_statement : Prop :=
  forall (Rs : ocaml_state -> readings) (Xs : ocaml_state -> expr_readings)
    (Us : ocaml_state -> up_readings) (Ws : ocaml_state -> rewrite_readings)
    (Is : ocaml_state -> inline_readings) (good : good_type)
    (s : ocaml_state) (uacc : UAt) (tenv : Typing_env.t) (after : answers),
    answers_related_unchanged Rs Xs Us Ws Is good s uacc tenv after ->
    answers_related Rs Xs Us Ws Is good s uacc tenv after.
