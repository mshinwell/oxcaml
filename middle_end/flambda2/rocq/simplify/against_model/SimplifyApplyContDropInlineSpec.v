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


(* The theorem here, proved in SimplifyApplyContDropInlineProofs.v, is about
   [rebuild_apply_cont] (Simplify_apply_cont_expr.v) on an [Apply_cont] whose
   continuation has, in the upwards environment, a rewrite with a reading as
   a mask ([rewrite_mask]) and the entry [Linearly_used_and_inlinable].
   README.md explains the terms reading, contract, model and Rocq text of
   Simplify.

   This is the case of a non-recursive [Let_cont] whose handler is inlined at
   its one use: a rewrite is recorded for its continuation before that entry
   (Simplify_let_cont_expr.v, [rebuild_single_non_recursive_handler]).
   Simplify keeps the arguments that the mask keeps (EB.rewrite_apply_cont),
   then puts the rebuilt handler in place of the application, under a [Let]
   of each parameter to its kept argument, except where the argument is the
   variable of that same parameter (inline_linearly_used_continuation).

   The statement is that of SimplifyApplyContInlineSpec.v with this rewrite
   in place of no rewrite. It assumes seven groups of contracts and the
   claims [create_simple_is_simple] and [simple_equal_is_equality]. Suppose
   that [after_rebuild] gives [Q] on return for each rebuilt term with a
   reading [e'] and each accumulator that the last premise describes: [e']
   is [let_params] over the parameters that [own_mask] keeps, and
   [rebuilt_under] (FlambdaModelExitsSpec.v) accepts it as a rebuilding of
   [ac_m] under [answers_dropping] of [answers_through]. Then
   [rebuild_apply_cont] gives [Q] on return. *)

From Stdlib Require Import ZArith List.
From OxCamlFlambda2 Require FlambdaTermLanguage FlambdaBindersSpec FlambdaValueSpec
  FlambdaSemanticsSpec FlambdaContainerTypesSpec FlambdaNominalSpec
  FlambdaUnusedParamsSpec FlambdaInlineSpec.
From OxCamlFlambda2Types Require FlambdaTypingEnv.
From Simplify Require Import Port_monad Kit_laws.
Require Simplify.Simplify_apply_cont_expr.
Require Simplify.env.Upwards_acc.
From Simplify.decl Require Apply_cont_expr Apply_cont_rewrite_id
  Rebuilt_expr Simple Simplify_common Upwards_acc.
From SimplifyAgainstModel Require FlambdaModelExitsSpec.
From SimplifyAgainstModel Require Import
  FlambdaPortIntArithOtherSideResultSpec.
From SimplifyAgainstModel Require Export SimplifyExprInlineContractsSpec
  SimplifyExprRewriteContractsSpec.
Import ListNotations.

(* [ac] has the reading [ac_m]. The readings of the replacement arguments
   [args] are canonical elements of the arguments of [ac_m] under [tenv].
   The rebuilt handler has the reading [handler'] ([inlined_to]). *)

Definition rebuild_ac_dropped_inlined_statement : Prop :=
  forall (R : readings) (X : expr_readings) (U : up_readings)
    (I : inline_readings) (W : rewrite_readings),
    cmaps X -> apply_conts X -> up_texts X -> up_terms R X U ->
    inline_texts X -> inline_terms R X U I -> create_simple_is_simple ->
    simple_equal_is_equality R ->
    rewrites R X W ->
    forall (good good' : FlambdaTypingEnv.Typing_env.t ->
                         FlambdaValueSpec.static_env ->
                         FlambdaSemanticsStateSpec.env -> Prop)
      (tenv target_env : FlambdaTypingEnv.Typing_env.t)
      (after : FlambdaModelExitsSpec.answers) (mask : list bool)
      (params : list FlambdaIdentifiers.variable)
      (metadata : FlambdaTermLanguage.handler_metadata)
      (handler handler' : FlambdaTermLanguage.expr)
      (names : list FlambdaIdentifiers.variable) (ac_m : FlambdaApplyContExpr.apply_cont)
      (ac : Simplify.decl.Apply_cont_expr.t)
      (args : list Simplify.decl.Simple.t)
      (id : Simplify.decl.Apply_cont_rewrite_id.t)
      (uacc : Simplify.decl.Upwards_acc.t)
      (after_rebuild : Simplify.decl.Simplify_common.after_rebuild)
      (Q : Simplify.decl.Rebuilt_expr.t * Simplify.decl.Upwards_acc.t
           -> Prop),
      apply_cont_described R X tenv ac_m ac args ->
      (* CR-someday mshinwell: The next four premises leave out an
         [Apply_cont] with a trap action, a use that the specialisation map
         sends to another continuation, a continuation with a shortcut, and a
         rewrite that adds parameters, uses one as an invariant, or records
         for a use extra arguments that are not empty or are invalid. *)
      FlambdaApplyContExpr.ac_trap_action ac_m = None ->
      specialised_to X U uacc (fst (fst (ac_parts X ac))) id = None ->
      shortcut_of X uacc (fst (fst (ac_parts X ac))) = None ->
      rewrite_mask X W uacc (fst (fst (ac_parts X ac))) mask ->
      inlined_to X U I uacc (fst (fst (ac_parts X ac))) params
        (FlambdaTermLanguage.hm_params_kinds metadata) handler' ->
      (* CR-someday mshinwell: The next three premises leave out an
         accumulator that does not rebuild terms, parameters that are not
         distinct, and a parameter bound by a [Let] of the inlining that is
         free in the argument of one of those [Let]s. Simplify's text checks
         neither of the last two. *)
      uacc_rebuilds X I uacc ->
      FlambdaContainerTypesSpec.distinct params = true ->
      (forall args_m : list FlambdaIdentifiers.simple,
         Forall2 (simple_reads R) (FlambdaUnusedParamsSpec.keep mask args)
           args_m ->
         forall x : FlambdaIdentifiers.variable,
           In x (FlambdaUnusedParamsSpec.keep (own_mask params args_m) params)
           -> ~ FlambdaFreeNamesRelationsSpec.var_free_in_simples x
                  (FlambdaUnusedParamsSpec.keep (own_mask params args_m)
                     args_m)) ->
      FlambdaModelExitsSpec.application_starts good good' params metadata
        tenv (FlambdaUnusedParamsSpec.keep mask (FlambdaApplyContExpr.ac_args ac_m))
        target_env ->
      FlambdaModelExitsSpec.answers_stable params after ->
      FlambdaModelExitsSpec.rebuilt_under good' target_env after handler
        handler' ->
      uacc_names X U uacc names ->
      (forall (re : Simplify.decl.Rebuilt_expr.t)
         (uacc' : Simplify.decl.Upwards_acc.t) (e' : FlambdaTermLanguage.expr),
         rebuilt_reads X re e' ->
         FlambdaModelExitsSpec.rebuilt_under good tenv
           (FlambdaModelExitsSpec.answers_dropping
              (FlambdaApplyContExpr.ac_continuation ac_m) (Some mask)
              (FlambdaModelExitsSpec.answers_through
                 (FlambdaApplyContExpr.ac_continuation ac_m) params metadata handler
                 after))
           (FlambdaTermLanguage.Apply_cont ac_m) e' ->
         (exists args_m : list FlambdaIdentifiers.simple,
            Forall2 (simple_reads R) (FlambdaUnusedParamsSpec.keep mask args)
              args_m
            /\ e'
               = FlambdaInlineSpec.let_params
                   (FlambdaUnusedParamsSpec.keep (own_mask params args_m)
                      params)
                   (FlambdaUnusedParamsSpec.keep (own_mask params args_m)
                      (FlambdaTermLanguage.hm_params_kinds metadata))
                   (FlambdaUnusedParamsSpec.keep (own_mask params args_m)
                      args_m)
                   handler') ->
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
