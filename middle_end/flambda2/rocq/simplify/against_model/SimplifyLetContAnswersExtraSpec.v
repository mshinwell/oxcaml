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

(* This file defines [answers_related_extra], a relation of an upwards
   accumulator and the answers, and states two theorems, proved in
   SimplifyLetContAnswersExtraProofs.v, that the relation gives each of its
   two parts. It follows no file of the compiler. README.md explains the
   terms reading, model and the way up.

   The relation is [answers_related_at_use]
   (SimplifyLetContAnswersAtUseSpec.v) together with [extra_answers_related]
   (SimplifyExprExtraUseReadingsSpec.v), in which [Ps] is a reading of the
   uses of continuations whose rewrites add extra arguments. It is about each
   continuation with a rewrite in the upwards environment, and the masks of
   its parameters and of its extra parameters that [rewrite_reads_extra]
   relates to that rewrite. Where the continuation stays ([stays_kept]: it
   is not inlinable, or is a return or exception continuation), there are
   metadata, [passes] (what may be passed for the extra parameters) and
   answers [after0], for all uses at once, such that: the given answers
   permit every ending that the leaf answers [answers_masked_at] permit, and
   at each exit where the given answers permit some ending but not [Fails],
   the leaf answers permit one too ([answers_weaker]); and at each use that
   [Ps] names, [passes_at_use] holds and [passes] and [after0] are stable at
   each variable of the [Let]s of the use. Where the continuation is
   unreachable ([unreachable_kept]), the given answers permit every ending
   at its exits. The first branch gives premises of
   [rebuild_apply_cont_extra_statement] (SimplifyApplyContExtraSpec.v), the
   second of [rebuild_apply_cont_extra_unreachable_statement]. *)

From Stdlib Require Import ZArith List.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaValueSpec FlambdaSemanticsSpec FlambdaBindersSpec.
From OxCamlFlambda2Types Require Import FlambdaTypingEnv.
From Simplify Require Import Port_monad Kit_laws.
From Simplify.decl Require Apply_cont_rewrite_id Continuation
  Upwards_acc.
From SimplifyAgainstModel Require Import FlambdaModelExitsSpec.
From SimplifyAgainstModel Require Import SimplifyExprInductionSpec
  SimplifyLetContUpClausesSpec SimplifyExprRewriteUnchangedSpec
  SimplifyLetContAnswersUnchangedSpec SimplifyExprInlineUseReadingsSpec
  SimplifyLetContAnswersAtUseSpec SimplifyExprExtraUseReadingsSpec.
(* The names of the states are imported last. *)
From SimplifyAgainstModel Require Import SimplifyStatesSpec
  SimplifyCodesDecl SimplifyReachedSpec SimplifyTextCallsSpec.
Import ListNotations.

Local Abbreviation UAt := Simplify.decl.Upwards_acc.t.

(* [answers_related_at_use] and, at the readings of the state [s],
   [extra_answers_related]. [Ps] gives the uses of continuations whose
   rewrites add extra arguments. *)
Definition answers_related_extra (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings) (Us : ocaml_state -> up_readings)
    (Ws : ocaml_state -> rewrite_readings)
    (Is : ocaml_state -> inline_readings)
    (Iu : ocaml_state -> inline_use_readings)
    (Ps : ocaml_state -> extra_use_readings) (good : good_type)
    (s : ocaml_state) (uacc : UAt) (tenv : Typing_env.t) (after : answers)
    : Prop :=
  answers_related_at_use Rs Xs Us Ws Is Iu good s uacc tenv after
  /\ extra_answers_related (Xs s) (Ws s) (Ps s) good uacc after.

(* The relation gives [answers_related_at_use], whatever [Ps]. *)
Definition answers_related_extra_gives_statement : Prop :=
  forall (Rs : ocaml_state -> readings) (Xs : ocaml_state -> expr_readings)
    (Us : ocaml_state -> up_readings) (Ws : ocaml_state -> rewrite_readings)
    (Is : ocaml_state -> inline_readings)
    (Iu : ocaml_state -> inline_use_readings)
    (Ps : ocaml_state -> extra_use_readings) (good : good_type)
    (s : ocaml_state) (uacc : UAt) (tenv : Typing_env.t) (after : answers),
    answers_related_extra Rs Xs Us Ws Is Iu Ps good s uacc tenv after ->
    answers_related_at_use Rs Xs Us Ws Is Iu good s uacc tenv after.

(* The relation gives [extra_answers_related] at the readings of the state. *)
Definition answers_related_extra_gives_extra_statement : Prop :=
  forall (Rs : ocaml_state -> readings) (Xs : ocaml_state -> expr_readings)
    (Us : ocaml_state -> up_readings) (Ws : ocaml_state -> rewrite_readings)
    (Is : ocaml_state -> inline_readings)
    (Iu : ocaml_state -> inline_use_readings)
    (Ps : ocaml_state -> extra_use_readings) (good : good_type)
    (s : ocaml_state) (uacc : UAt) (tenv : Typing_env.t) (after : answers),
    answers_related_extra Rs Xs Us Ws Is Iu Ps good s uacc tenv after ->
    extra_answers_related (Xs s) (Ws s) (Ps s) good uacc after.
