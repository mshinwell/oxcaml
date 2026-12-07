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


(* Definitions for the uses of a continuation whose rewrite adds extra
   arguments: an optional reading for each use ([extra_use_readings]), and
   what the answers owe at such a continuation ([extra_answers_related]).
   The file has no theorem, follows no file of the compiler and names no
   function of the Rocq text of Simplify. README.md explains the terms
   reading, the way up and Rocq text of Simplify. The answers ([answers],
   FlambdaModelExitsSpec.v) say how the rebuilt term may end where the term
   leaves.

   When the environment keeps the continuation, the statements in
   SimplifyApplyContExtraSpec.v and SimplifyApplyContExtraLetSpec.v ask
   [passes_at_use] at the application's environment and extra arguments.
   The [Let_cont] chooses what values the extra parameters may receive
   ([passes]). A continuation can have several uses. At an upwards
   accumulator, the reading looks up a use by its continuation and rewrite
   identifier. The identifier is the key in [Apply_cont_rewrite.extra_args].

   For a kept continuation, binding any one variable of the added [Let]s
   must preserve [passes] and the answers [after0]. If the environment
   marks the continuation Invalid, [after] must permit every ending at an
   exit by that continuation. *)

From Stdlib Require Import List.
From OxCamlFlambda2 Require FlambdaTermLanguage FlambdaKind
  FlambdaValueSpec FlambdaSemanticsSpec FlambdaExitWorldSpec.
From OxCamlFlambda2Types Require FlambdaTypingEnv.
From Simplify Require Import Port_monad Kit_laws.
From Simplify.decl Require Apply_cont_rewrite Apply_cont_rewrite_id
  Continuation Upwards_acc.
From SimplifyAgainstModel Require FlambdaModelExitsSpec
  FlambdaModelLetContExtraMaskedSpec SimplifyApplyContExtraSpec.
From SimplifyAgainstModel Require Import SimplifyExprReadingsSpec
  SimplifyExprRewriteReadingsSpec SimplifyExprUpRelationSpec.
Import ListNotations.

Local Abbreviation Lt :=
  (FlambdaIdentifiers.variable * FlambdaKind.flambda_kind
   * FlambdaTermLanguage.named)%type.

(* In the kept extra-argument case, the way up of an [Apply_cont]
   requires a reading that matches this application. *)
Record extra_use_readings : Type := {
  (* A reading gives the typing environment inside the added [Let]s, the
     model arguments and extra arguments, and the [Let]s in extra-argument
     order. *)
  extra_use :
    Simplify.decl.Upwards_acc.t -> Simplify.decl.Continuation.t ->
    Simplify.decl.Apply_cont_rewrite_id.t ->
    option
      (FlambdaTypingEnv.Typing_env.t * list FlambdaIdentifiers.simple
       * list FlambdaIdentifiers.simple * list Lt)
}.

(* At each continuation whose rewrite has a reading as two masks: for
   [stays_kept], some metadata, [passes] and [after0] must satisfy
   [answers_weaker] from the masked answers to [after]. Each use with a
   reading must satisfy [passes_at_use] for the application without a trap.
   No statement of this folder gives this relation where the compiler makes
   the extra arguments of a [Let_cont], from the aliases of the flow analysis
   or from unboxing. *)
Definition extra_answers_related (X : expr_readings)
    (W : rewrite_readings) (P : extra_use_readings)
    (good : FlambdaTypingEnv.Typing_env.t -> FlambdaValueSpec.static_env ->
            FlambdaSemanticsStateSpec.env -> Prop)
    (uacc : Simplify.decl.Upwards_acc.t)
    (after : FlambdaModelExitsSpec.answers) : Prop :=
  forall (k : Simplify.decl.Continuation.t)
    (rw : Simplify.decl.Apply_cont_rewrite.t)
    (mask extra_mask : list bool),
    rewrite_of X uacc k = Some rw ->
    SimplifyApplyContExtraSpec.rewrite_reads_extra W rw mask extra_mask ->
    (SimplifyApplyContExtraSpec.stays_kept X uacc k ->
     exists (metadata : FlambdaTermLanguage.handler_metadata)
       (passes :
          FlambdaSemanticsStateSpec.env -> FlambdaExitWorldSpec.exit_world ->
          list FlambdaValueSpec.value -> Prop)
       (after0 : FlambdaModelExitsSpec.answers),
       answers_weaker
         (FlambdaModelLetContExtraMaskedSpec.answers_masked_at (cont_of X k)
            metadata (Some mask)
            (SimplifyApplyContExtraSpec.places_of mask extra_mask)
            (Some extra_mask) passes after0)
         after
       /\ forall (id : Simplify.decl.Apply_cont_rewrite_id.t)
            (tenv_u : FlambdaTypingEnv.Typing_env.t)
            (args_u extra_u : list FlambdaIdentifiers.simple) (lets_u : list Lt),
            extra_use P uacc k id = Some (tenv_u, args_u, extra_u, lets_u) ->
            SimplifyApplyContExtraSpec.passes_at_use good tenv_u metadata
              extra_mask passes
              (FlambdaApplyContExpr.Apply_cont_expr (cont_of X k) args_u None)
              extra_u
            /\ forall (x : FlambdaIdentifiers.variable)
                 (kind : FlambdaKind.flambda_kind)
                 (d : FlambdaTermLanguage.named),
                 In (x, kind, d) lets_u ->
                 FlambdaModelLetContExtraMaskedSpec.passes_stable [x] passes
                 /\ FlambdaModelExitsSpec.answers_stable [x] after0)
    /\ (SimplifyApplyContExtraSpec.unreachable_kept X uacc k ->
        forall (vars : FlambdaSemanticsStateSpec.env)
          (w : FlambdaExitWorldSpec.exit_world)
          (o : FlambdaModelExitsSpec.ending),
          FlambdaExitWorldSpec.exit_cont w = cont_of X k -> after vars w o).
