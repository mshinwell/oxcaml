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

(* THE RELATION OF AN ACCUMULATOR AND THE ANSWERS, WITH WHAT IS OWED
   AT A CONTINUATION WHOSE REWRITE ADDS EXTRA ARGUMENTS. A definition
   and two statements; the proofs are in
   SimplifyLetContAnswersExtraProofs.v.

   WHY. SimplifyApplyContExtraSpec.v has two statements of the way up
   of an [Apply_cont] whose rewrite adds extra arguments. One is of a
   continuation that stays ([rebuild_apply_cont_extra_statement]):
   among its premises is [passes_at_use] at the use, and among what
   it hands on is that the rebuilt term is a rebuilding of the
   application under the answers of the model's leaf with extra
   arguments ([answers_masked_at]). The other is of a continuation
   that is unreachable
   ([rebuild_apply_cont_extra_unreachable_statement]): among its
   premises is that the answers permit every ending at the exits by
   the continuation. [extra_answers_related] of
   SimplifyExprExtraUseReadingsSpec.v is a relation of an accumulator
   and the answers with one branch for each. IT HAS TWO BRANCHES,
   EACH UNDER ITS OWN GUARD. For every continuation for which the
   upwards environment of the accumulator holds a rewrite
   ([rewrite_of]) and every two masks that the rewrite reads as
   ([rewrite_reads_extra]):
   - WHERE THE CONTINUATION STAYS ([stays_kept]: what the upwards
     environment of the accumulator holds for it, [cont_in_env], is
     [Non_inlinable_zero_arity], [Non_inlinable_non_zero_arity] or
     [Toplevel_or_function_return_or_exn_continuation]): there are
     one metadata, one [passes] and one answers [after0], the same
     for all the uses, with [answers_weaker]
     (SimplifyExprUpRelationSpec.v) from the answers of the model's
     leaf with extra arguments ([answers_masked_at] at the
     continuation, the metadata, the two masks, the places
     [places_of] of the two masks, [passes] and [after0]) to the
     answers given; and, at each use that the reading [extra_use]
     names, [passes_at_use], at [good], of that metadata, the second
     mask and [passes], at the application of the continuation to the
     arguments read, with no trap action, at the environment and the
     extra arguments read; and, at each variable of the [Let]s read
     at that use, [passes_stable] of [passes] and [answers_stable] of
     [after0];
   - WHERE IT IS UNREACHABLE ([unreachable_kept]: what that
     environment holds for it is [Invalid]): the answers given permit
     every ending at every exit by the continuation. This branch has
     no metadata, no [passes], no answers of the model's leaf and no
     use.
   It has no third branch: at a continuation that neither stays nor
   is unreachable, both branches hold of any answers.

   The files of the relation [answers_related_at_use]
   (SimplifyLetContAnswersAtUseSpec.v,
   SimplifyLetContAnswersUnchangedSpec.v,
   SimplifyLetContUpClausesSpec.v) do not name [passes_at_use]. The
   definition here ([answers_related_extra]) is
   [answers_related_at_use] and [extra_answers_related] together, at
   the readings of the state; the readings of the uses with extra
   arguments ([Ps]) are one more argument, after the readings of
   uses ([Iu]).

   THE TWO STATEMENTS: the new relation gives
   [answers_related_at_use], so what is shown from that relation is
   shown from this one; and it gives [extra_answers_related] at the
   readings of the state.

   WHAT NO STATEMENT OF THIS FILE SHOWS: that the new conjunct
   ([extra_answers_related]) holds at some accumulator, in either
   branch. OF THE BRANCH WHERE THE CONTINUATION STAYS: where a
   [Let_cont] keeps its handler with extra parameters, the branch is
   owed where the answers of the [Let_cont] are made: the metadata,
   [passes] and [after0] with [answers_weaker], and, at each use
   that the reading names, [passes_at_use], by what the extra
   arguments are at that use, and the two stabilities; this file
   says nothing of what the extra arguments are. OF THE BRANCH WHERE
   IT IS UNREACHABLE: this file shows of no answers that they permit
   every ending at every exit by the continuation.

   This file follows no file of the compiler: it names predicates
   and readings of these proofs and no function of the Rocq text of
   Simplify. *)

From Stdlib Require Import ZArith List.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaValueSpec FlambdaSemanticsSpec FlambdaBindersSpec.
From OxCamlFlambda2Types Require Import FlambdaTypingEnv.
From SimplifyPort Require Import Port_monad Kit_laws.
From SimplifyPort.decl Require Apply_cont_rewrite_id Continuation
  Upwards_acc.
From SimplifyPortAgainstModel Require Import FlambdaModelExitsSpec.
From SimplifyPortAgainstModel Require Import SimplifyExprInductionSpec
  SimplifyLetContUpClausesSpec SimplifyExprRewriteUnchangedSpec
  SimplifyLetContAnswersUnchangedSpec SimplifyExprInlineUseReadingsSpec
  SimplifyLetContAnswersAtUseSpec SimplifyExprExtraUseReadingsSpec.
(* The names of the states, last. *)
From SimplifyPortAgainstModel Require Import SimplifyStatesSpec
  SimplifyCodesDecl SimplifyReachedSpec SimplifyTextCallsSpec.
Import ListNotations.

Local Abbreviation UAt := SimplifyPort.decl.Upwards_acc.t.

(* THE ACCUMULATOR IS RELATED TO THE ANSWERS, ALSO AT A CONTINUATION
   WHOSE REWRITE ADDS EXTRA ARGUMENTS: [answers_related_at_use]
   (SimplifyLetContAnswersAtUseSpec.v) AND [extra_answers_related]
   (SimplifyExprExtraUseReadingsSpec.v) at the readings of the state.
   The second has TWO BRANCHES, for each continuation for which the
   upwards environment of the accumulator holds a rewrite and each
   two masks that the rewrite reads as ([rewrite_reads_extra]). WHERE
   THE CONTINUATION STAYS ([stays_kept]): one metadata, one [passes]
   and one answers [after0] with [answers_weaker] from the answers
   of the model's leaf with extra arguments ([answers_masked_at], of
   [passes] and [after0]) to the answers given, and, at each use
   that the reading of such uses names, what may be passed there
   ([passes_at_use]) and, at each variable of the [Let]s of that
   use, [passes_stable] of [passes] and [answers_stable] of
   [after0]. WHERE IT IS UNREACHABLE ([unreachable_kept]): the
   answers given permit every ending at every exit by it. The head
   has each branch with its arguments. The readings of such uses
   ([Ps]) are one more argument, after the readings of uses. *)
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

(* THE NEW RELATION GIVES [answers_related_at_use], at every reading
   of the uses with extra arguments. *)
Definition answers_related_extra_gives_statement : Prop :=
  forall (Rs : ocaml_state -> readings) (Xs : ocaml_state -> expr_readings)
    (Us : ocaml_state -> up_readings) (Ws : ocaml_state -> rewrite_readings)
    (Is : ocaml_state -> inline_readings)
    (Iu : ocaml_state -> inline_use_readings)
    (Ps : ocaml_state -> extra_use_readings) (good : good_type)
    (s : ocaml_state) (uacc : UAt) (tenv : Typing_env.t) (after : answers),
    answers_related_extra Rs Xs Us Ws Is Iu Ps good s uacc tenv after ->
    answers_related_at_use Rs Xs Us Ws Is Iu good s uacc tenv after.

(* THE NEW RELATION GIVES WHAT THE ANSWERS OWE AT A CONTINUATION WHOSE
   REWRITE ADDS EXTRA ARGUMENTS ([extra_answers_related]: its two
   branches, each under its guard), at the readings of the state: the
   form in which the way up of an [Apply_cont] under such a rewrite
   takes it. *)
Definition answers_related_extra_gives_extra_statement : Prop :=
  forall (Rs : ocaml_state -> readings) (Xs : ocaml_state -> expr_readings)
    (Us : ocaml_state -> up_readings) (Ws : ocaml_state -> rewrite_readings)
    (Is : ocaml_state -> inline_readings)
    (Iu : ocaml_state -> inline_use_readings)
    (Ps : ocaml_state -> extra_use_readings) (good : good_type)
    (s : ocaml_state) (uacc : UAt) (tenv : Typing_env.t) (after : answers),
    answers_related_extra Rs Xs Us Ws Is Iu Ps good s uacc tenv after ->
    extra_answers_related (Xs s) (Ws s) (Ps s) good uacc after.
