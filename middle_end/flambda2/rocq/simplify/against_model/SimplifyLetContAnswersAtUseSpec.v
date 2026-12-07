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

(* This file defines [answers_related_at_use], a relation of an upwards
   accumulator and the answers [after] for the choice of the induction over
   a term, and states that it gives [answers_related_unchanged]
   (SimplifyLetContAnswersUnchangedSpec.v) at every reading of uses. The
   answers say how the rebuilt term may end at each exit of the term
   ([answers], FlambdaModelExitsSpec.v). The proof is in
   SimplifyLetContAnswersAtUseProofs.v. README.md explains the terms reading,
   model, the choice and the induction over a term.

   For a handler to inline at its one use ([inlined_to]),
   [answers_related_unchanged] requires [application_starts] for some typing
   environment and arguments. The way up of the application at that use
   needs it for its own environment and arguments
   ([rebuild_apply_cont_inlined], SimplifyApplyContInlineSpec.v). The
   compiler's entry holds no identifier or environment of the use. If the
   reading of uses [inlined_use] (SimplifyExprInlineUseReadingsSpec.v) gives
   a rewrite identifier, a typing environment of the model and arguments,
   the new relation requires [application_starts] at that environment and
   those arguments.

   With no rewrite, the entry has the model handler's parameters and kinds.
   With a mask, it has those the mask keeps, and [application_starts] holds
   for the kept arguments of any use the reading gives. These clauses serve
   [rebuild_apply_cont_inlined], [rebuild_ac_dropped_inlined] and their
   bridges [relates_through] and [relates_dropped_inlined]. *)

From Stdlib Require Import ZArith List.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaValueSpec FlambdaSemanticsSpec FlambdaBindersSpec
  FlambdaUnusedParamsSpec.
From OxCamlFlambda2 Require FlambdaContainerTypesSpec.
From OxCamlFlambda2Types Require Import FlambdaTypingEnv.
From Simplify Require Import Port_monad Kit_laws.
From Simplify.decl Require Apply_cont_rewrite_id Continuation
  Upwards_acc.
From SimplifyAgainstModel Require Import FlambdaModelExitsSpec.
From SimplifyAgainstModel Require FlambdaModelParamsDroppedSpec.
From SimplifyAgainstModel Require Import SimplifyExprInductionSpec
  SimplifyLetContUpClausesSpec SimplifyExprRewriteUnchangedSpec
  SimplifyLetContAnswersUnchangedSpec SimplifyExprInlineUseReadingsSpec.
(* The names of the states are imported last. *)
From SimplifyAgainstModel Require Import SimplifyStatesSpec
  SimplifyCodesDecl SimplifyReachedSpec SimplifyTextCallsSpec.
Import ListNotations.

Local Abbreviation UAt := Simplify.decl.Upwards_acc.t.
Local Abbreviation Kc := Simplify.decl.Continuation.t.

(* [uacc] is related to [after] as in [answers_related_unchanged], and
   each entry [k] to inline, with parameters [kept_params], kinds [kept_kinds]
   and rebuilt handler [handler'], satisfies the clauses below. No statement
   of this folder gives this relation of the upwards accumulator of a run of
   the compiler. *)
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
         (kept_kinds : list flambda_kind) (handler' : FlambdaTermLanguage.expr),
         inlined_to (Xs s) (Us s) (Is s) uacc k kept_params kept_kinds
           handler' ->
         exists (target tenv_use : Typing_env.t) (args : list simple),
           application_starts good good (handler_params (handler_of k))
             (handler_metadata_of (handler_of k)) tenv_use args target
           /\ answers_stable (handler_params (handler_of k)) after
           /\ rebuilt_under good target after (handler_body (handler_of k))
                handler'
           (* With no rewrite for [k], the entry has the parameters and kinds
              of the model's handler. *)
           /\ (rewrite_of (Xs s) uacc k = None ->
               kept_params = handler_params (handler_of k)
               /\ kept_kinds
                  = hm_params_kinds (handler_metadata_of (handler_of k)))
           (* Under a rewrite whose reading is [mask] ([rewrite_mask]), it has
              those that [mask] keeps. *)
           /\ (forall mask : list bool,
                 rewrite_mask (Xs s) (Ws s) uacc k mask ->
                 kept_params = keep mask (handler_params (handler_of k))
                 /\ kept_kinds
                    = keep mask
                        (hm_params_kinds
                           (handler_metadata_of (handler_of k))))
           (* If [Iu] gives a use of [k], [application_starts] holds at its
              environment and arguments, with [target]. *)
           /\ (forall (rid : Simplify.decl.Apply_cont_rewrite_id.t)
                 (tenv_a : Typing_env.t) (args_a : list simple),
                 inlined_use (Iu s) uacc k = Some (rid, tenv_a, args_a) ->
                 application_starts good good
                   (handler_params (handler_of k))
                   (handler_metadata_of (handler_of k)) tenv_a args_a
                   target)
           (* Under a rewrite whose reading is [mask], for metadata [md_k] that
              [mask] keeps ([metadata_kept]) and some [target_k]: the
              handler's parameters are distinct, [answers_stable] holds at
              the kept parameters, [handler'] is a rebuilding of the handler's
              body under [target_k], and [application_starts] holds at the use
              that [Iu] gives, with the arguments that [mask] keeps. *)
           /\ forall mask : list bool,
                rewrite_mask (Xs s) (Ws s) uacc k mask ->
                exists (md_k : handler_metadata) (target_k : Typing_env.t),
                  FlambdaModelParamsDroppedSpec.metadata_kept (Some mask)
                    (handler_metadata_of (handler_of k)) md_k
                  /\ FlambdaContainerTypesSpec.distinct (handler_params (handler_of k))
                     = true
                  /\ answers_stable kept_params after
                  /\ rebuilt_under good target_k after
                       (handler_body (handler_of k)) handler'
                  /\ forall
                       (rid : Simplify.decl.Apply_cont_rewrite_id.t)
                       (tenv_a : Typing_env.t) (args_a : list simple),
                       inlined_use (Iu s) uacc k
                       = Some (rid, tenv_a, args_a) ->
                       application_starts good good kept_params md_k
                         tenv_a (keep mask args_a) target_k.

(* The new relation gives [answers_related_unchanged], at every reading of
   uses [Iu]. *)
Definition answers_related_at_use_gives_statement : Prop :=
  forall (Rs : ocaml_state -> readings) (Xs : ocaml_state -> expr_readings)
    (Us : ocaml_state -> up_readings) (Ws : ocaml_state -> rewrite_readings)
    (Is : ocaml_state -> inline_readings)
    (Iu : ocaml_state -> inline_use_readings) (good : good_type)
    (s : ocaml_state) (uacc : UAt) (tenv : Typing_env.t) (after : answers),
    answers_related_at_use Rs Xs Us Ws Is Iu good s uacc tenv after ->
    answers_related_unchanged Rs Xs Us Ws Is good s uacc tenv after.
