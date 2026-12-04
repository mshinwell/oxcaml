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


(* The two bridges here are about an [Apply_cont] by a continuation [k]
   whose rewrite has a reading as a mask. The premise [uacc_relates]
   (SimplifyExprUpRelationSpec.v) relates an upwards accumulator to the
   answers [after]: what the rebuilt term may do after each exit of the
   term. README.md explains the terms reading, model and Rocq text of Simplify.

   On the way up (the rebuilding of terms), two theorems conclude
   [rebuilt_under] under answers that keep only the parameters of the
   handler that the mask keeps: [rebuild_ac_dropped_forwarded]
   (SimplifyApplyContDropForwardSpec.v), where [k] has a shortcut, and
   [rebuild_ac_dropped_inlined] (SimplifyApplyContDropInlineSpec.v), where
   the handler of [k] is inlined at its one use. [after] keeps all the
   parameters of the handler. Each bridge states that the first judgement
   gives [rebuilt_under] under [after].

   The facts on the dropped parameters come from two clauses of
   [uacc_relates]: [mask_fits] (the mask has an entry for each parameter,
   and the dropped ones are not free in the handler), and that they are not
   free in the arguments of the shortcut's target. Both bridges assume that
   the mask has an entry for each argument of the [Apply_cont]; at a use
   that is not specialised, applying this rewrite to arguments of another
   length raises a fatal error. The bridge of the inlined handler also
   assumes that the parameters of the handler are distinct, and that
   [metadata'] has the kind and subkind lists that the mask keeps from the
   metadata of the handler ([metadata_kept]). *)

From Stdlib Require Import ZArith List.
From OxCamlFlambda2 Require FlambdaModel FlambdaSemanticsSpec
  FlambdaExitWorldSpec FlambdaUnusedParamsSpec FlambdaNominalSpec
  FlambdaMapSpec.
From SimplifyAgainstModel Require FlambdaModelExitsSpec
  FlambdaModelParamsDroppedSpec.
From SimplifyAgainstModel Require Export SimplifyExprUpRelationSpec.
Import ListNotations.

(* A rewrite and a shortcut: the judgement of [rebuild_ac_dropped_forwarded]
   gives [rebuilt_under] under [after]. *)
Definition relates_dropped_forwarded_statement : Prop :=
  forall R X U W I handler_of uacc after k mask target good tenv
    (ac_m : FlambdaModel.apply_cont) (e' : FlambdaModel.expr),
    uacc_relates R X U W I handler_of uacc after ->
    cont_of X k = FlambdaModel.ac_continuation ac_m ->
    rewrite_mask X W uacc k mask ->
    shortcut_to R X W uacc k
      (FlambdaUnusedParamsSpec.keep mask (handler_params (handler_of k)))
      target ->
    length (FlambdaModel.ac_args ac_m) = length mask ->
    FlambdaModelExitsSpec.rebuilt_under good tenv
      (FlambdaModelExitsSpec.answers_dropping
         (FlambdaModel.ac_continuation ac_m) (Some mask)
         (FlambdaModelExitsSpec.answers_forwarded
            (FlambdaModel.ac_continuation ac_m)
            (FlambdaUnusedParamsSpec.keep mask
               (handler_params (handler_of k)))
            target after))
      (FlambdaModel.Apply_cont ac_m) e' ->
    FlambdaModelExitsSpec.rebuilt_under good tenv after
      (FlambdaModel.Apply_cont ac_m) e'.

(* A rewrite and an inlined handler: the judgement of
   [rebuild_ac_dropped_inlined] gives [rebuilt_under] under [after].
   [metadata'] is the metadata that [answers_through] takes for the kept
   parameters. *)
Definition relates_dropped_inlined_statement : Prop :=
  forall R X U W I handler_of uacc after k mask handler'
    (metadata' : FlambdaModel.handler_metadata) good tenv
    (ac_m : FlambdaModel.apply_cont) (e' : FlambdaModel.expr),
    uacc_relates R X U W I handler_of uacc after ->
    cont_of X k = FlambdaModel.ac_continuation ac_m ->
    shortcut_of X uacc k = None ->
    rewrite_mask X W uacc k mask ->
    inlined_to X U I uacc k
      (FlambdaUnusedParamsSpec.keep mask (handler_params (handler_of k)))
      (FlambdaUnusedParamsSpec.keep mask
         (FlambdaModel.hm_params_kinds (handler_metadata_of (handler_of k))))
      handler' ->
    (* CR-someday mshinwell: This premise leaves out metadata whose kind or
       subkind list differs from the one that the mask keeps from the
       metadata of the handler. *)
    FlambdaModelParamsDroppedSpec.metadata_kept (Some mask)
      (handler_metadata_of (handler_of k)) metadata' ->
    (* CR-someday mshinwell: This premise leaves out a [Let_cont] whose
       handler binds one name twice; nothing here proves that such a
       [Let_cont] cannot occur. *)
    FlambdaMapSpec.distinct (handler_params (handler_of k)) = true ->
    length (FlambdaModel.ac_args ac_m) = length mask ->
    FlambdaModelExitsSpec.rebuilt_under good tenv
      (FlambdaModelExitsSpec.answers_dropping
         (FlambdaModel.ac_continuation ac_m) (Some mask)
         (FlambdaModelExitsSpec.answers_through
            (FlambdaModel.ac_continuation ac_m)
            (FlambdaUnusedParamsSpec.keep mask
               (handler_params (handler_of k)))
            metadata' (handler_body (handler_of k)) after))
      (FlambdaModel.Apply_cont ac_m) e' ->
    FlambdaModelExitsSpec.rebuilt_under good tenv after
      (FlambdaModel.Apply_cont ac_m) e'.
