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

(* The theorem here, proved in SimplifyApplyContForwardProofs.v, is about
   [rebuild_apply_cont] (Simplify_apply_cont_expr.v) where the upwards
   environment records a shortcut for the continuation of the [Apply_cont].
   The shortcut has the parameters [params] and the application [target] as a
   reading ([shortcut_to], SimplifyExprRewriteReadingsSpec.v). Simplify puts
   [target] in place, with the arguments for the parameters. README.md
   explains the terms reading, contract, model and Rocq text of Simplify.

   The theorem assumes five groups of contracts and the premises of the
   statement. By [apply_cont_described] (SimplifyExprReadingsSpec.v), [ac]
   has the model's [ac_m] as a reading and [args] have canonical elements of
   the arguments of [ac_m] under [tenv] as readings. By [uacc_names], the
   free names of [uacc] have [names] as a reading. Last, take a rebuilt term
   [re] with a reading [e'] that rebuilds [ac_m] under [tenv] with the answers
   [answers_forwarded] ([rebuilt_under], FlambdaModelExitsSpec.v), and an
   accumulator [uacc'] with the upwards environment and creation accumulator
   of [uacc] whose free names have [names] and those of [e'] as a reading: if
   [after_rebuild] returns on them, [Q] holds of its result. The answers are
   [after] except at an exit by the continuation of [ac_m], answered by the
   exit of [target] with the parameters bound to the values of the exit in
   order, as far as both lists go, or by [Fails] where an argument of
   [target] has no value.

   Under all these premises, [Q] holds of any result that
   [rebuild_apply_cont] returns. This file follows no file of the compiler. *)

From Stdlib Require Import ZArith List.
From OxCamlFlambda2 Require FlambdaTermLanguage FlambdaBindersSpec FlambdaValueSpec
  FlambdaSemanticsSpec.
From OxCamlFlambda2Types Require FlambdaTypingEnv.
From Simplify Require Import Port_monad Kit_laws.
Require Simplify.Simplify_apply_cont_expr.
Require Simplify.env.Upwards_acc.
From Simplify.decl Require Apply_cont_expr Apply_cont_rewrite_id
  Rebuilt_expr Simple Simplify_common Upwards_acc.
From SimplifyAgainstModel Require FlambdaModelExitsSpec.
From SimplifyAgainstModel Require Export SimplifyExprRewriteContractsSpec.
Import ListNotations.

Definition rebuild_apply_cont_forwarded_statement : Prop :=
  forall (R : readings) (X : expr_readings) (U : up_readings)
    (W : rewrite_readings),
    cmaps X -> apply_conts X -> up_texts X -> up_terms R X U ->
    rewrites R X W ->
    forall (good : FlambdaTypingEnv.Typing_env.t ->
                   FlambdaValueSpec.static_env -> FlambdaSemanticsStateSpec.env ->
                   Prop)
      (tenv : FlambdaTypingEnv.Typing_env.t)
      (after : FlambdaModelExitsSpec.answers)
      (params : list FlambdaIdentifiers.variable)
      (target : FlambdaApplyContExpr.apply_cont)
      (names : list FlambdaIdentifiers.variable) (ac_m : FlambdaApplyContExpr.apply_cont)
      (ac : Simplify.decl.Apply_cont_expr.t)
      (args : list Simplify.decl.Simple.t)
      (id : Simplify.decl.Apply_cont_rewrite_id.t)
      (uacc : Simplify.decl.Upwards_acc.t)
      (after_rebuild : Simplify.decl.Simplify_common.after_rebuild)
      (Q : Simplify.decl.Rebuilt_expr.t * Simplify.decl.Upwards_acc.t
           -> Prop),
      apply_cont_described R X tenv ac_m ac args ->
      (* CR-someday mshinwell: This premise leaves out an [Apply_cont] with
         a trap action. *)
      FlambdaApplyContExpr.ac_trap_action ac_m = None ->
      (* CR-someday mshinwell: This premise leaves out a use that the
         specialisation map sends to another continuation. *)
      specialised_to X U uacc (fst (fst (ac_parts X ac))) id = None ->
      (* CR-someday mshinwell: This premise leaves out a continuation with
         both a shortcut and a rewrite of its arguments. Only a continuation
         bound by a [Let_cont] has a shortcut, and Simplify records a rewrite
         for every such continuation ([rebuild_single_non_recursive_handler],
         Simplify_let_cont_expr.v), so with [shortcut_to] this premise leaves
         out every [Apply_cont] that Simplify makes. *)
      rewrite_of X uacc (fst (fst (ac_parts X ac))) = None ->
      shortcut_to R X W uacc (fst (fst (ac_parts X ac))) params target ->
      (* CR-someday mshinwell: This premise leaves out parameters that are
         not distinct. *)
      NoDup params ->
      (* CR-someday mshinwell: This premise leaves out a target whose
         continuation is inlined in place or unreachable. *)
      target_stays X uacc target ->
      uacc_names X U uacc names ->
      (forall (re : Simplify.decl.Rebuilt_expr.t)
         (uacc' : Simplify.decl.Upwards_acc.t) (e' : FlambdaTermLanguage.expr),
         rebuilt_reads X re e' ->
         FlambdaModelExitsSpec.rebuilt_under good tenv
           (FlambdaModelExitsSpec.answers_forwarded
              (FlambdaApplyContExpr.ac_continuation ac_m) params target after)
           (FlambdaTermLanguage.Apply_cont ac_m) e' ->
         ue_of X uacc' = ue_of X uacc ->
         Simplify.env.Upwards_acc.creation_dacc (ua_text X uacc')
         = Simplify.env.Upwards_acc.creation_dacc (ua_text X uacc) ->
         uacc_names X U uacc'
           (names ++ FlambdaBindersSpec.free_variables_of_expr e') ->
         if_returns (after_rebuild re uacc') Q) ->
      if_returns
        (Simplify.Simplify_apply_cont_expr.rebuild_apply_cont args id ac
           uacc after_rebuild)
        Q.
