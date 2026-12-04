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


(* THE BRIDGES OF THE TWO CASES WITH A REWRITE of the relation
   [uacc_relates] (SimplifyExprUpRelationSpec.v): the theorems of the
   way up of an [Apply_cont] whose continuation has a rewrite that
   reads as a mask, then a shortcut ([rebuild_ac_dropped_forwarded],
   SimplifyApplyContDropForwardSpec.v) or a handler inlined at its one
   use ([rebuild_ac_dropped_inlined], SimplifyApplyContDropInlineSpec.v),
   conclude [rebuilt_under] under answers that keep only the parameters
   that the mask keeps; the relation's [after] answers with all the
   parameters of the handler. Each statement here says that the first
   judgement gives the second, for an [Apply_cont] of the continuation.

   THE FACTS ON THE DROPPED PARAMETERS ARE READ FROM THE RELATION (its
   two clauses of a rewrite: [mask_fits], and the target's arguments),
   which owes them; see the head of SimplifyExprUpRelationSpec.v.
   THREE NAMED PREMISES, each shown in the statements, and what each
   shuts out of a real [Let_cont]:
   - THE LENGTHS MATCH: the mask has an entry for each argument of the
     application. It shuts out no call of the way up of an [Apply_cont]
     that returns, in the two cases here (a rewrite, and a use that is
     not specialised): where a mask and the arguments differ in length,
     the text stops with a fatal error, and stopping is not returning.
     It is still a premise of the statements: nothing here proves it.
   - THE PARAMETERS OF THE HANDLER ARE DISTINCT (the inlined handler):
     it shuts out a [Let_cont] that binds one name twice, which nothing
     here proves impossible.
   - THE METADATA OF THE ENTRY IS THAT OF THE HANDLER KEPT BY THE MASK
     ([metadata_kept], the inlined handler): it shuts out an entry
     recorded with other kinds than the handler's kept ones.

   No REACH line: the statements are about the model's answers and the
   relation, and name no function of Simplify.

   This file follows the definitions of the model and of the relation;
   it names no function of Simplify's text and writes out none. *)

From Stdlib Require Import ZArith List.
From OxCamlFlambda2 Require FlambdaModel FlambdaSemanticsSpec
  FlambdaExitWorldSpec FlambdaUnusedParamsSpec FlambdaNominalSpec
  FlambdaMapSpec.
From SimplifyPortAgainstModel Require FlambdaModelExitsSpec
  FlambdaModelParamsDroppedSpec.
From SimplifyPortAgainstModel Require Export SimplifyExprUpRelationSpec.
Import ListNotations.

(* A rewrite, then a shortcut. *)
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

(* A rewrite, then the handler inlined. *)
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
    FlambdaModelParamsDroppedSpec.metadata_kept (Some mask)
      (handler_metadata_of (handler_of k)) metadata' ->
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
