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


(* THE USES OF A CONTINUATION WHOSE REWRITE ADDS EXTRA ARGUMENTS: A
   READING, AND WHAT THE ANSWERS OWE AT SUCH A CONTINUATION. Definitions
   only; no statement, no law.

   WHY. The leaf of an [Apply_cont] whose rewrite adds extra arguments
   (SimplifyApplyContExtraSpec.v, SimplifyApplyContExtraLetSpec.v)
   takes the model's [passes_at_use] at the environment of the
   application and at its extra arguments. What may be passed for the
   extra parameters ([passes]) is chosen where the answers of the
   [Let_cont] are made, which does not see the application; and such a
   continuation has many uses. So each use is named by a reading, by
   the continuation and the rewrite identifier of the use (the key of
   the extra arguments of the rewrite: [Apply_cont_rewrite.extra_args]).

   THE RECORD [extra_use_readings]: its one field is a FUNCTION. MEANT:
   for a continuation and a rewrite identifier of a use of it, the
   environment of the application inside the [Let]s that the rewrite
   puts around it, the arguments of the application and its extra
   arguments as the model's, and those [Let]s, in the order of the
   extra arguments. NO LAW IS ASKED OF IT: the clause of the way up of
   an [Apply_cont] asks that the reading at its own continuation and
   identifier is of its own environment, arguments, extra arguments
   and [Let]s.

   THE DEFINITION [extra_answers_related]: at the accumulator, for each
   continuation whose rewrite reads as two masks
   ([rewrite_reads_extra]), where it stays ([stays_kept]): SOME
   metadata, [passes] and answers [after0] such that the answers of
   the model's leaf, [answers_masked_at] at the places
   [places_of mask extra_mask], are weaker than [after]; and at each
   use that the reading names, [passes_at_use] at the application of
   the continuation to the arguments read, with no trap action, at the
   environment read, and [passes] and [after0] stable at each variable
   of its [Let]s. Where it is unreachable ([unreachable_kept]): [after]
   permits every ending at the exits by it.

   This file follows no file of the compiler: it names predicates and
   readings of these proofs and no function of the Rocq text of
   Simplify. *)

From Stdlib Require Import List.
From OxCamlFlambda2 Require FlambdaModel FlambdaKindModel
  FlambdaValueSpec FlambdaSemanticsSpec FlambdaExitWorldSpec.
From OxCamlFlambda2Types Require FlambdaTypingEnv.
From SimplifyPort Require Import Port_monad Kit_laws.
From SimplifyPort.decl Require Apply_cont_rewrite Apply_cont_rewrite_id
  Continuation Upwards_acc.
From SimplifyPortAgainstModel Require FlambdaModelExitsSpec
  FlambdaModelLetContExtraMaskedSpec SimplifyApplyContExtraSpec.
From SimplifyPortAgainstModel Require Import SimplifyExprReadingsSpec
  SimplifyExprRewriteReadingsSpec SimplifyExprUpRelationSpec.
Import ListNotations.

Local Abbreviation Lt :=
  (FlambdaModel.variable * FlambdaKindModel.flambda_kind
   * FlambdaModel.named)%type.

Record extra_use_readings : Type := {
  (* A use of a continuation, by its rewrite identifier, if it reads:
     the environment inside its [Let]s, its arguments, its extra
     arguments and its [Let]s. *)
  extra_use :
    SimplifyPort.decl.Upwards_acc.t -> SimplifyPort.decl.Continuation.t ->
    SimplifyPort.decl.Apply_cont_rewrite_id.t ->
    option
      (FlambdaTypingEnv.Typing_env.t * list FlambdaModel.simple
       * list FlambdaModel.simple * list Lt)
}.

(* WHAT THE ANSWERS OWE AT A CONTINUATION WHOSE REWRITE ADDS EXTRA
   ARGUMENTS (above). *)
Definition extra_answers_related (X : expr_readings)
    (W : rewrite_readings) (P : extra_use_readings)
    (good : FlambdaTypingEnv.Typing_env.t -> FlambdaValueSpec.static_env ->
            FlambdaSemanticsSpec.env -> Prop)
    (uacc : SimplifyPort.decl.Upwards_acc.t)
    (after : FlambdaModelExitsSpec.answers) : Prop :=
  forall (k : SimplifyPort.decl.Continuation.t)
    (rw : SimplifyPort.decl.Apply_cont_rewrite.t)
    (mask extra_mask : list bool),
    rewrite_of X uacc k = Some rw ->
    SimplifyApplyContExtraSpec.rewrite_reads_extra W rw mask extra_mask ->
    (SimplifyApplyContExtraSpec.stays_kept X uacc k ->
     exists (metadata : FlambdaModel.handler_metadata)
       (passes :
          FlambdaSemanticsSpec.env -> FlambdaExitWorldSpec.exit_world ->
          list FlambdaValueSpec.value -> Prop)
       (after0 : FlambdaModelExitsSpec.answers),
       answers_weaker
         (FlambdaModelLetContExtraMaskedSpec.answers_masked_at (cont_of X k)
            metadata (Some mask)
            (SimplifyApplyContExtraSpec.places_of mask extra_mask)
            (Some extra_mask) passes after0)
         after
       /\ forall (id : SimplifyPort.decl.Apply_cont_rewrite_id.t)
            (tenv_u : FlambdaTypingEnv.Typing_env.t)
            (args_u extra_u : list FlambdaModel.simple) (lets_u : list Lt),
            extra_use P uacc k id = Some (tenv_u, args_u, extra_u, lets_u) ->
            SimplifyApplyContExtraSpec.passes_at_use good tenv_u metadata
              extra_mask passes
              (FlambdaModel.Apply_cont_expr (cont_of X k) args_u None)
              extra_u
            /\ forall (x : FlambdaModel.variable)
                 (kind : FlambdaKindModel.flambda_kind)
                 (d : FlambdaModel.named),
                 In (x, kind, d) lets_u ->
                 FlambdaModelLetContExtraMaskedSpec.passes_stable [x] passes
                 /\ FlambdaModelExitsSpec.answers_stable [x] after0)
    /\ (SimplifyApplyContExtraSpec.unreachable_kept X uacc k ->
        forall (vars : FlambdaSemanticsSpec.env)
          (w : FlambdaExitWorldSpec.exit_world)
          (o : FlambdaModelExitsSpec.ending),
          FlambdaExitWorldSpec.exit_cont w = cont_of X k -> after vars w o).
