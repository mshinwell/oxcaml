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

(* The theorem here, proved in SimplifyApplyContDropProofs.v, is about
   [rebuild_apply_cont] (Simplify_apply_cont_expr.v) on an [Apply_cont] whose
   continuation has, in the upwards environment, a rewrite whose mask selects
   the arguments to keep, with no entries for extra parameter uses and no
   extra arguments at any use ([rewrite_reads],
   SimplifyExprRewriteReadingsSpec.v). README.md explains the terms reading,
   contract, model and Rocq text of Simplify. This file follows no file of
   the compiler.

   The theorem assumes five groups of contracts and the premises below. The
   continuation has no shortcut, and either its handler is not inlinable, or
   it is a return or exception continuation, or the upwards environment
   marks it as [Invalid] ([stays_dropping], [unreachable_dropping]). For an
   exit by this continuation, [answers_dropping] gives [after] the exit with
   only the argument values that the mask keeps. By [uacc_answers_dropping],
   [after] permits only that exit in the first two cases and only [Fails] in
   the last. In the last case Simplify builds [Invalid]. Suppose that
   [after_rebuild] gives [Q] on return whenever it is called with a rebuilt
   term that has a reading [e'] which [rebuilt_under]
   (FlambdaModelExitsSpec.v) accepts as a rebuilding of [Apply_cont ac_m]
   under [good], [tenv] and [answers_dropping] of the continuation of
   [ac_m], [mask] and [after], and with an accumulator that has the
   upwards environment and creation accumulator of [uacc] and name
   occurrences with the reading [names] followed by the free variables of
   [e']. Then [rebuild_apply_cont] gives [Q] on return. *)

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

(* [ac] has the reading [ac_m]; [args] have readings that are canonical
   elements of its arguments under [tenv] at the normal name mode, and the
   name occurrences of [uacc] have the reading [names]. *)
Definition rebuild_apply_cont_dropping_statement : Prop :=
  forall (R : readings) (X : expr_readings) (U : up_readings)
    (W : rewrite_readings),
    cmaps X -> apply_conts X -> up_texts X -> up_terms R X U ->
    rewrites R X W ->
    forall (good : FlambdaTypingEnv.Typing_env.t ->
                   FlambdaValueSpec.static_env -> FlambdaSemanticsStateSpec.env ->
                   Prop)
      (tenv : FlambdaTypingEnv.Typing_env.t)
      (after : FlambdaModelExitsSpec.answers) (mask : list bool)
      (names : list FlambdaIdentifiers.variable) (ac_m : FlambdaApplyContExpr.apply_cont)
      (ac : Simplify.decl.Apply_cont_expr.t)
      (args : list Simplify.decl.Simple.t)
      (id : Simplify.decl.Apply_cont_rewrite_id.t)
      (uacc : Simplify.decl.Upwards_acc.t)
      (after_rebuild : Simplify.decl.Simplify_common.after_rebuild)
      (Q : Simplify.decl.Rebuilt_expr.t * Simplify.decl.Upwards_acc.t
           -> Prop),
      apply_cont_described R X tenv ac_m ac args ->
      (* CR-someday mshinwell: The next three premises leave out an
         [Apply_cont] with a trap action, a use that the specialisation map
         sends to another continuation, a continuation with a shortcut or
         whose handler is inlined in place, and a rewrite that adds
         parameters, uses one as an invariant, or records for a use extra
         arguments that are not empty or are invalid. *)
      FlambdaApplyContExpr.ac_trap_action ac_m = None ->
      specialised_to X U uacc (fst (fst (ac_parts X ac))) id = None ->
      stays_dropping X W uacc (fst (fst (ac_parts X ac))) mask
      \/ unreachable_dropping X W uacc (fst (fst (ac_parts X ac))) mask ->
      uacc_answers_dropping X W uacc (fst (fst (ac_parts X ac))) mask after ->
      uacc_names X U uacc names ->
      (forall (re : Simplify.decl.Rebuilt_expr.t)
         (uacc' : Simplify.decl.Upwards_acc.t) (e' : FlambdaTermLanguage.expr),
         rebuilt_reads X re e' ->
         FlambdaModelExitsSpec.rebuilt_under good tenv
           (FlambdaModelExitsSpec.answers_dropping
              (FlambdaApplyContExpr.ac_continuation ac_m) (Some mask) after)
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
