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


(* These bridges concern an [Apply_cont] whose continuation has a rewrite
   with a keep/drop mask. They assume [uacc_relates]
   (SimplifyExprUpRelationSpec.v), which relates the upwards accumulator to
   the endings [after] permits at each exit.
   For a shortcut (SimplifyApplyContDropForwardSpec.v) or a handler inlined
   at its one use (SimplifyApplyContDropInlineSpec.v), the rebuilding theorem
   gives [rebuilt_under] under answers that use only the kept parameters.
   Each bridge gives that judgement under [after], using all the parameters.

   The relation supplies [mask_fits]: one mask entry per handler parameter,
   with no dropped parameter free in the handler. For a shortcut, none is
   free in the target arguments either. Both bridges assume one mask entry
   per argument; at a use that is not specialised, a mismatch is fatal.
   Inlining requires distinct handler parameters and matching metadata:
   [metadata'] has the handler's kind and subkind lists filtered by the mask.
   README.md explains the common terms. *)

From Stdlib Require Import ZArith List.
From OxCamlFlambda2 Require FlambdaTermLanguage FlambdaSemanticsSpec
  FlambdaExitWorldSpec FlambdaUnusedParamsSpec FlambdaNominalSpec
  FlambdaContainerTypesSpec.
From SimplifyAgainstModel Require FlambdaModelExitsSpec
  FlambdaModelParamsDroppedSpec.
From SimplifyAgainstModel Require Export SimplifyExprUpRelationSpec.
Import ListNotations.

(* A rewrite and a shortcut: the judgement of [rebuild_ac_dropped_forwarded]
   gives [rebuilt_under] under [after]. *)
Definition relates_dropped_forwarded_statement : Prop :=
  forall R X U W I handler_of uacc after k mask target good tenv
    (ac_m : FlambdaApplyContExpr.apply_cont) (e' : FlambdaTermLanguage.expr),
    uacc_relates R X U W I handler_of uacc after ->
    cont_of X k = FlambdaApplyContExpr.ac_continuation ac_m ->
    rewrite_mask X W uacc k mask ->
    shortcut_to R X W uacc k
      (FlambdaUnusedParamsSpec.keep mask (handler_params (handler_of k)))
      target ->
    length (FlambdaApplyContExpr.ac_args ac_m) = length mask ->
    FlambdaModelExitsSpec.rebuilt_under good tenv
      (FlambdaModelExitsSpec.answers_dropping
         (FlambdaApplyContExpr.ac_continuation ac_m) (Some mask)
         (FlambdaModelExitsSpec.answers_forwarded
            (FlambdaApplyContExpr.ac_continuation ac_m)
            (FlambdaUnusedParamsSpec.keep mask
               (handler_params (handler_of k)))
            target after))
      (FlambdaTermLanguage.Apply_cont ac_m) e' ->
    FlambdaModelExitsSpec.rebuilt_under good tenv after
      (FlambdaTermLanguage.Apply_cont ac_m) e'.

(* A rewrite and an inlined handler: the judgement of
   [rebuild_ac_dropped_inlined] gives [rebuilt_under] under [after].
   [metadata'] is the metadata that [answers_through] takes for the kept
   parameters. *)
Definition relates_dropped_inlined_statement : Prop :=
  forall R X U W I handler_of uacc after k mask handler'
    (metadata' : FlambdaTermLanguage.handler_metadata) good tenv
    (ac_m : FlambdaApplyContExpr.apply_cont) (e' : FlambdaTermLanguage.expr),
    uacc_relates R X U W I handler_of uacc after ->
    cont_of X k = FlambdaApplyContExpr.ac_continuation ac_m ->
    shortcut_of X uacc k = None ->
    rewrite_mask X W uacc k mask ->
    inlined_to X U I uacc k
      (FlambdaUnusedParamsSpec.keep mask (handler_params (handler_of k)))
      (FlambdaUnusedParamsSpec.keep mask
         (FlambdaTermLanguage.hm_params_kinds (handler_metadata_of (handler_of k))))
      handler' ->
    (* CR-someday mshinwell: This premise leaves out metadata whose kind or
       subkind list differs from the one that the mask keeps from the
       metadata of the handler. *)
    FlambdaModelParamsDroppedSpec.metadata_kept (Some mask)
      (handler_metadata_of (handler_of k)) metadata' ->
    (* CR-someday mshinwell: This premise leaves out a [Let_cont] whose
       handler binds one name twice; nothing here proves that such a
       [Let_cont] cannot occur. *)
    FlambdaContainerTypesSpec.distinct (handler_params (handler_of k)) = true ->
    length (FlambdaApplyContExpr.ac_args ac_m) = length mask ->
    FlambdaModelExitsSpec.rebuilt_under good tenv
      (FlambdaModelExitsSpec.answers_dropping
         (FlambdaApplyContExpr.ac_continuation ac_m) (Some mask)
         (FlambdaModelExitsSpec.answers_through
            (FlambdaApplyContExpr.ac_continuation ac_m)
            (FlambdaUnusedParamsSpec.keep mask
               (handler_params (handler_of k)))
            metadata' (handler_body (handler_of k)) after))
      (FlambdaTermLanguage.Apply_cont ac_m) e' ->
    FlambdaModelExitsSpec.rebuilt_under good tenv after
      (FlambdaTermLanguage.Apply_cont ac_m) e'.
