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
   THE INDUCTION OVER A TERM, WITH WHAT AN INLINABLE ENTRY OWES AT ITS
   ONE USE. A definition and one statement; the proof is in
   SimplifyLetContAnswersAtUseProofs.v.

   WHY. The relation of the choice ([answers_related_unchanged] of
   SimplifyLetContAnswersUnchangedSpec.v, after [answers_related] of
   SimplifyLetContUpClausesSpec.v) says, of a continuation that the
   upwards environment has a handler to inline for, that SOME
   environment of a use and SOME arguments start the handler. The way
   up of the application that is that use has its own environment and
   its own arguments, and the landed rule of an application inlined
   ([rebuild_apply_cont_inlined], SimplifyApplyContInlineSpec.v) takes
   that the application starts the handler AT THOSE. Nothing ties the
   two. The exits of the application do not: the variables of a use in
   the model's [exits_shown] are some variables, not those of the
   machine at the exit. And the compiler's data do not name the use at
   the way up: the entry holds no identifier and no environment, and
   the accumulator of creation has no use of the continuation left
   (the tester's test 16, 1 December 2026: at every such application
   of its eight sets; what stands there is that the simplified handler
   has one rewrite identifier, that of the application).

   SO THE USE IS NAMED BY A READING: [inlined_use] of the kit owner's
   SimplifyExprInlineUseReadingsSpec.v, for a continuation that has an
   entry to inline: the rewrite identifier of its one use, with the
   environment and the arguments that the way down read at that use,
   as the model's. No law is asked of it there.

   THE DEFINITION ([answers_related_at_use]) is
   [answers_related_unchanged] with four more things owed by an
   inlinable entry; the first three are FOR THE SAME ENVIRONMENT OF
   THE HANDLER.
   - Where the reading names a use of the entry, the application at
     the environment and the arguments of that use starts the
     handler. The readings of uses ([Iu]) are one more argument, after
     the readings of entries. The way up of an application may then
     ask, as its own condition, that the reading at its continuation
     is of its own identifier, environment and arguments.
   - WHERE NO REWRITE IS RECORDED FOR THE CONTINUATION, THE PARAMETERS
     AND THE KINDS OF THE ENTRY ARE THOSE OF THE MODEL'S HANDLER
     ([handler_of], which is inside the relation). The landed rule of
     an application inlined and the landed bridge [relates_through]
     take the entry at the parameters and the kinds of that handler; a
     clause outside the relation has no name for it, and reads the
     entry at some parameters and kinds. (Second cut, 1 December 2026,
     asked by the writer of the way up of an application.)
   - WHERE THE REWRITE OF THE CONTINUATION READS AS A MASK
     ([rewrite_mask]), the parameters and the kinds of the entry are
     those of the model's handler that the mask keeps. It is for the
     landed rule of an application inlined under a rewrite that
     drops arguments ([rebuild_ac_dropped_inlined],
     SimplifyApplyContDropInlineSpec.v); a rewrite that does nothing
     reads as the mask that keeps every parameter. (Third cut, the
     same day: by a reading of the text a rewrite is recorded for the
     continuation of a [Let_cont] before its entry, so the case of no
     rewrite may be that of no entry of a run.)
   - WHERE THE REWRITE OF THE CONTINUATION READS AS A MASK, THE START
     AND THE REBUILDING AT THE PARAMETERS KEPT. For some metadata that
     are the handler's kept by the mask ([metadata_kept],
     FlambdaModelParamsDroppedSpec.v) and SOME ENVIRONMENT
     [target_k], which need not be the environment above: the
     parameters of the model's handler are distinct; the answers are
     stable at the parameters kept; the term of the entry is a
     rebuilding of the handler's body under [target_k]; and, where
     the reading names a use of the entry, the application at the
     environment of that use and at the arguments that the mask
     keeps starts the handler at the parameters kept and those
     metadata, under [target_k]. It is what the landed rule
     [rebuild_ac_dropped_inlined] and the landed bridge
     [relates_dropped_inlined] (SimplifyExprUpRelationRwSpec.v) take
     beside the third thing. It is asked BESIDE the start at all the
     parameters; nothing here derives one from the other. (Fourth
     cut, the same day, asked by the writer of the way up of an
     application.)

   THE STATEMENT ([answers_related_at_use_gives_statement]): the new
   relation gives [answers_related_unchanged], at every reading of
   uses.

   WHAT IS NOT HERE. NOTHING GIVES THE NEW RELATION OF AN ACCUMULATOR
   OF A RUN. The reading is of no datum of the compiler: where it
   reads nothing the new part says nothing, and nothing here shows
   that a reading with the meaning above exists along a run.

   This file follows no file of the compiler: it names predicates and
   readings of these proofs and no function of the Rocq text of
   Simplify. *)

From Stdlib Require Import ZArith List.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaValueSpec FlambdaSemanticsSpec FlambdaBindersSpec
  FlambdaUnusedParamsSpec.
From OxCamlFlambda2 Require FlambdaMapSpec.
From OxCamlFlambda2Types Require Import FlambdaTypingEnv.
From SimplifyPort Require Import Port_monad Kit_laws.
From SimplifyPort.decl Require Apply_cont_rewrite_id Continuation
  Upwards_acc.
From SimplifyPortAgainstModel Require Import FlambdaModelExitsSpec.
From SimplifyPortAgainstModel Require FlambdaModelParamsDroppedSpec.
From SimplifyPortAgainstModel Require Import SimplifyExprInductionSpec
  SimplifyLetContUpClausesSpec SimplifyExprRewriteUnchangedSpec
  SimplifyLetContAnswersUnchangedSpec SimplifyExprInlineUseReadingsSpec.
(* The names of the states, last. *)
From SimplifyPortAgainstModel Require Import SimplifyStatesSpec
  SimplifyCodesDecl SimplifyReachedSpec SimplifyTextCallsSpec.
Import ListNotations.

Local Abbreviation UAt := SimplifyPort.decl.Upwards_acc.t.
Local Abbreviation Kc := SimplifyPort.decl.Continuation.t.

(* THE ACCUMULATOR IS RELATED TO THE ANSWERS, ALSO WHERE A REWRITE
   CHANGES NOTHING, AND EACH INLINABLE ENTRY HAS WHAT THE WAY UP OF ITS
   APPLICATION TAKES, AT ITS ONE USE: [answers_related_unchanged] and,
   for the same environment [target] of the handler: where no rewrite
   is recorded for the continuation, the parameters and the kinds of
   the entry are those of the model's handler; where its rewrite reads
   as a mask, they are those that the mask keeps; where the reading
   of uses names a use of the entry (a rewrite identifier, an
   environment and arguments), the application at that environment
   and those arguments starts the handler. AND, for every mask that
   the rewrite reads as, for some metadata kept by the mask and some
   environment [target_k]: the parameters of the handler are
   distinct, the answers are stable at the parameters kept, the term
   of the entry is a rebuilding of the handler's body under
   [target_k], and the application at the environment of the use
   named and the arguments that the mask keeps starts the handler at
   the parameters kept, under [target_k]. *)
Definition answers_related_at_use (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings) (Us : ocaml_state -> up_readings)
    (Ws : ocaml_state -> rewrite_readings)
    (Is : ocaml_state -> inline_readings)
    (Iu : ocaml_state -> inline_use_readings) (good : good_type)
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
                handler'
           /\ (rewrite_of (Xs s) uacc k = None ->
               kept_params = handler_params (handler_of k)
               /\ kept_kinds
                  = hm_params_kinds (handler_metadata_of (handler_of k)))
           /\ (forall mask : list bool,
                 rewrite_mask (Xs s) (Ws s) uacc k mask ->
                 kept_params = keep mask (handler_params (handler_of k))
                 /\ kept_kinds
                    = keep mask
                        (hm_params_kinds
                           (handler_metadata_of (handler_of k))))
           /\ (forall (rid : SimplifyPort.decl.Apply_cont_rewrite_id.t)
                 (tenv_a : Typing_env.t) (args_a : list simple),
                 inlined_use (Iu s) uacc k = Some (rid, tenv_a, args_a) ->
                 application_starts good good
                   (handler_params (handler_of k))
                   (handler_metadata_of (handler_of k)) tenv_a args_a
                   target)
           /\ forall mask : list bool,
                rewrite_mask (Xs s) (Ws s) uacc k mask ->
                exists (md_k : handler_metadata) (target_k : Typing_env.t),
                  FlambdaModelParamsDroppedSpec.metadata_kept (Some mask)
                    (handler_metadata_of (handler_of k)) md_k
                  /\ FlambdaMapSpec.distinct (handler_params (handler_of k))
                     = true
                  /\ answers_stable kept_params after
                  /\ rebuilt_under good target_k after
                       (handler_body (handler_of k)) handler'
                  /\ forall
                       (rid : SimplifyPort.decl.Apply_cont_rewrite_id.t)
                       (tenv_a : Typing_env.t) (args_a : list simple),
                       inlined_use (Iu s) uacc k
                       = Some (rid, tenv_a, args_a) ->
                       application_starts good good kept_params md_k
                         tenv_a (keep mask args_a) target_k.

(* THE NEW RELATION GIVES THE RELATION WITH THE CASE OF A REWRITE THAT
   CHANGES NOTHING, at every reading of uses. *)
Definition answers_related_at_use_gives_statement : Prop :=
  forall (Rs : ocaml_state -> readings) (Xs : ocaml_state -> expr_readings)
    (Us : ocaml_state -> up_readings) (Ws : ocaml_state -> rewrite_readings)
    (Is : ocaml_state -> inline_readings)
    (Iu : ocaml_state -> inline_use_readings) (good : good_type)
    (s : ocaml_state) (uacc : UAt) (tenv : Typing_env.t) (after : answers),
    answers_related_at_use Rs Xs Us Ws Is Iu good s uacc tenv after ->
    answers_related_unchanged Rs Xs Us Ws Is good s uacc tenv after.
