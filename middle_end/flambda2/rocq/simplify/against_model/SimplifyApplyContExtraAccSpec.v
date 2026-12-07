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


(* The two theorems here, proved in SimplifyApplyContExtraAccProofs.v, are
   about [rebuild_apply_cont] (Simplify_apply_cont_expr.v) on an [Apply_cont]
   whose continuation has a rewrite that may add extra arguments. README.md
   explains the terms reading, contract, model and Rocq text of Simplify.

   [rebuild_apply_cont_extra_lets_acc_statement] extends
   [rebuild_apply_cont_extra_lets_statement] (SimplifyApplyContExtraLetSpec.v),
   where the continuation is not inlinable or is a return or exception
   continuation ([stays_kept]) and an extra argument may be a new variable
   bound by a [Let]. [rebuild_apply_cont_extra_unreachable_acc_statement]
   extends [rebuild_apply_cont_extra_unreachable_statement]
   (SimplifyApplyContExtraSpec.v), where the upwards environment marks the
   continuation Invalid ([unreachable_kept]). Each assumes the same contracts
   and run premises as the statement it extends.
   The premise on [after_rebuild] concerns a rebuilt term with a reading [e']
   that [rebuilt_under] (FlambdaModelExitsSpec.v) accepts as a rebuilding of
   [ac_m] under the answers of the statement, and an upwards accumulator
   [uacc'] that agrees with [uacc] on the upwards environment, the creation
   accumulator, the lifted constants and the result of the flow analysis, and
   whose free names represent [names] together with the free variables of
   [e']. If [after_rebuild] gives [Q] for each such pair whenever it returns,
   then [rebuild_apply_cont] gives [Q] if it returns. Each theorem adds the
   agreement on these last two fields, which [the_acc_ok]
   (SimplifyExprCorrectBaseSpec.v) looks at; the accumulators that
   [UA.add_free_names] and [UA.add_cost_metrics] make from [uacc] keep them. *)

From Stdlib Require Import ZArith List.
From OxCamlFlambda2 Require FlambdaTermLanguage FlambdaKind FlambdaBindersSpec
  FlambdaValueSpec FlambdaSemanticsSpec FlambdaExitWorldSpec
  FlambdaRunUnderSpec FlambdaNominalSpec FlambdaUnusedParamsSpec.
From OxCamlFlambda2Types Require FlambdaTypingEnv
  FlambdaTypingEnvRefinementSpec.
From Simplify Require Import Port_monad Kit_laws.
Require Simplify.Simplify_apply_cont_expr Simplify.Apply_cont_rewrite.
Require Simplify.env.Upwards_acc.
From Simplify.decl Require Apply_cont_expr Apply_cont_rewrite
  Apply_cont_rewrite_id Continuation Flambda Flambda_primitive Rebuilt_expr
  Simple Simplify_common Upwards_acc.
From SimplifyAgainstModel Require FlambdaModelExitsSpec
  FlambdaModelLetContExtraMaskedSpec SimplifyExprInlineReadingsSpec
  SimplifyExprInlineContractsSpec.
From SimplifyAgainstModel Require Import SimplifyApplyContExtraSpec
  SimplifyApplyContExtraLetSpec.
From SimplifyAgainstModel Require Export SimplifyExprRewriteContractsSpec.
Import ListNotations.

Local Abbreviation Lt :=
  (FlambdaIdentifiers.variable * FlambdaKind.flambda_kind
   * FlambdaTermLanguage.named)%type.

(* [lets] are the [Let]s that bind the new extra arguments, and [tenv_in] is
   the environment inside them ([lets_start]). The answers in the premise on
   [after_rebuild] are [answers_masked_at]. *)
Definition rebuild_apply_cont_extra_lets_acc_statement : Prop :=
  forall (R : readings) (X : expr_readings) (U : up_readings)
    (W : rewrite_readings)
    (I : SimplifyExprInlineReadingsSpec.inline_readings)
    (PRp : Simplify.decl.Flambda_primitive.t -> FlambdaTermLanguage.named ->
           Prop)
    (PRt : Simplify.decl.Flambda.Named.t -> FlambdaTermLanguage.named -> Prop),
    cmaps X -> apply_conts X -> up_texts X -> up_terms R X U ->
    SimplifyExprInlineContractsSpec.inline_texts X ->
    SimplifyExprInlineContractsSpec.inline_terms R X U I ->
    rewrites R X W -> SimplifyApplyContExtraSpec.lists_extra ->
    extra_let_texts X U I PRp PRt ->
    forall (good : FlambdaTypingEnv.Typing_env.t ->
                   FlambdaValueSpec.static_env -> FlambdaSemanticsStateSpec.env ->
                   Prop)
      (tenv tenv_in : FlambdaTypingEnv.Typing_env.t)
      (after : FlambdaModelExitsSpec.answers)
      (metadata : FlambdaTermLanguage.handler_metadata)
      (mask extra_mask : list bool)
      (passes :
         FlambdaSemanticsStateSpec.env -> FlambdaExitWorldSpec.exit_world ->
         list FlambdaValueSpec.value -> Prop)
      (names : list FlambdaIdentifiers.variable) (ac_m : FlambdaApplyContExpr.apply_cont)
      (ac : Simplify.decl.Apply_cont_expr.t)
      (args : list Simplify.decl.Simple.t)
      (id : Simplify.decl.Apply_cont_rewrite_id.t)
      (uacc : Simplify.decl.Upwards_acc.t)
      (rw : Simplify.decl.Apply_cont_rewrite.t)
      (extra_m : list FlambdaIdentifiers.simple) (lets : list Lt)
      (after_rebuild : Simplify.decl.Simplify_common.after_rebuild)
      (Q : Simplify.decl.Rebuilt_expr.t * Simplify.decl.Upwards_acc.t
           -> Prop),
      apply_cont_described R X tenv ac_m ac args ->
      (* CR-someday mshinwell: [ac_trap_action], [specialised_to],
         [shortcut_of], [rewrite_of], [rewrite_reads_extra] and [use_extra_lets]
         leave out an [Apply_cont] with a trap action, a specialised use, a
         shortcut, a parameter or extra parameter used as an invariant, extra
         arguments recorded as Invalid for the use, an unused extra argument
         bound by a [Let], or a new binding with named arguments. *)
      FlambdaApplyContExpr.ac_trap_action ac_m = None ->
      specialised_to X U uacc (fst (fst (ac_parts X ac))) id = None ->
      shortcut_of X uacc (fst (fst (ac_parts X ac))) = None ->
      rewrite_of X uacc (fst (fst (ac_parts X ac))) = Some rw ->
      SimplifyApplyContExtraSpec.rewrite_reads_extra W rw mask extra_mask ->
      use_extra_lets R I PRp W rw id extra_mask extra_m lets ->
      SimplifyApplyContExtraSpec.stays_kept X uacc
        (fst (fst (ac_parts X ac))) ->
      (* CR-someday mshinwell: This premise leaves out an accumulator for which
         [are_rebuilding_terms] returns a mode that does not rebuild terms. *)
      SimplifyExprInlineReadingsSpec.uacc_rebuilds X I uacc ->
      length (FlambdaApplyContExpr.ac_args ac_m) = length mask ->
      length extra_m = length extra_mask ->
      (* The model's premises. *)
      lets_start good tenv (rev lets) tenv_in ->
      (forall s s' : FlambdaIdentifiers.simple,
         FlambdaTypingEnvRefinementSpec.canonical_in_terms tenv s s' ->
         FlambdaModelExitsSpec.simple_as good tenv_in s s') ->
      (forall (x : FlambdaIdentifiers.variable)
         (kind : FlambdaKind.flambda_kind) (d : FlambdaTermLanguage.named),
         In (x, kind, d) lets ->
         ~ FlambdaFreeNamesRelationsSpec.var_free_in_expr x
             (FlambdaTermLanguage.Apply_cont ac_m)
         /\ FlambdaModelLetContExtraMaskedSpec.passes_stable [x] passes
         /\ FlambdaModelExitsSpec.answers_stable [x] after) ->
      SimplifyApplyContExtraSpec.passes_at_use good tenv_in metadata
        extra_mask passes ac_m extra_m ->
      uacc_names X U uacc names ->
      (forall (re : Simplify.decl.Rebuilt_expr.t)
         (uacc' : Simplify.decl.Upwards_acc.t) (e' : FlambdaTermLanguage.expr),
         rebuilt_reads X re e' ->
         FlambdaModelExitsSpec.rebuilt_under good tenv
           (FlambdaModelLetContExtraMaskedSpec.answers_masked_at
              (FlambdaApplyContExpr.ac_continuation ac_m) metadata (Some mask)
              (SimplifyApplyContExtraSpec.places_of mask extra_mask)
              (Some extra_mask) passes after)
           (FlambdaTermLanguage.Apply_cont ac_m) e' ->
         ue_of X uacc' = ue_of X uacc ->
         Simplify.env.Upwards_acc.creation_dacc (ua_text X uacc')
         = Simplify.env.Upwards_acc.creation_dacc (ua_text X uacc) ->
         uacc_names X U uacc'
           (names ++ FlambdaBindersSpec.free_variables_of_expr e') ->
         Simplify.env.Upwards_acc.lifted_constants (ua_text X uacc')
         = Simplify.env.Upwards_acc.lifted_constants (ua_text X uacc)
         /\ Simplify.env.Upwards_acc.flow_result (ua_text X uacc')
            = Simplify.env.Upwards_acc.flow_result (ua_text X uacc) ->
         if_returns (after_rebuild re uacc') Q) ->
      if_returns
        (Simplify.Simplify_apply_cont_expr.rebuild_apply_cont args id ac
           uacc after_rebuild)
        Q.

(* The answers in the premise on [after_rebuild] are [after], which the
   statement asks to permit every ending at the exits by the continuation of
   [ac_m]. *)
Definition rebuild_apply_cont_extra_unreachable_acc_statement : Prop :=
  forall (R : readings) (X : expr_readings) (U : up_readings)
    (W : rewrite_readings),
    cmaps X -> apply_conts X -> up_texts X -> up_terms R X U ->
    rewrites R X W -> lists_extra ->
    forall (good : FlambdaTypingEnv.Typing_env.t ->
                   FlambdaValueSpec.static_env -> FlambdaSemanticsStateSpec.env ->
                   Prop)
      (tenv : FlambdaTypingEnv.Typing_env.t)
      (after : FlambdaModelExitsSpec.answers) (mask extra_mask : list bool)
      (names : list FlambdaIdentifiers.variable) (ac_m : FlambdaApplyContExpr.apply_cont)
      (ac : Simplify.decl.Apply_cont_expr.t)
      (args : list Simplify.decl.Simple.t)
      (id : Simplify.decl.Apply_cont_rewrite_id.t)
      (uacc : Simplify.decl.Upwards_acc.t)
      (rw : Simplify.decl.Apply_cont_rewrite.t)
      (extra_m : list FlambdaIdentifiers.simple)
      (after_rebuild : Simplify.decl.Simplify_common.after_rebuild)
      (Q : Simplify.decl.Rebuilt_expr.t * Simplify.decl.Upwards_acc.t
           -> Prop),
      apply_cont_described R X tenv ac_m ac args ->
      (* CR-someday mshinwell: [ac_trap_action], [specialised_to],
         [shortcut_of], [rewrite_of], [rewrite_reads_extra] and [use_extras]
         leave out an [Apply_cont] with a trap action, a specialised use, a
         shortcut, a parameter or extra parameter used as an invariant, or extra
         arguments that are recorded as Invalid for the use or are not already
         in scope. *)
      FlambdaApplyContExpr.ac_trap_action ac_m = None ->
      specialised_to X U uacc (fst (fst (ac_parts X ac))) id = None ->
      shortcut_of X uacc (fst (fst (ac_parts X ac))) = None ->
      rewrite_of X uacc (fst (fst (ac_parts X ac))) = Some rw ->
      rewrite_reads_extra W rw mask extra_mask ->
      use_extras R W rw id extra_m ->
      unreachable_kept X uacc (fst (fst (ac_parts X ac))) ->
      length (FlambdaApplyContExpr.ac_args ac_m) = length mask ->
      length extra_m = length extra_mask ->
      (forall (vars : FlambdaSemanticsStateSpec.env)
         (w : FlambdaExitWorldSpec.exit_world)
         (o : FlambdaModelExitsSpec.ending),
         FlambdaExitWorldSpec.exit_cont w = FlambdaApplyContExpr.ac_continuation ac_m
         -> after vars w o) ->
      uacc_names X U uacc names ->
      (forall (re : Simplify.decl.Rebuilt_expr.t)
         (uacc' : Simplify.decl.Upwards_acc.t) (e' : FlambdaTermLanguage.expr),
         rebuilt_reads X re e' ->
         FlambdaModelExitsSpec.rebuilt_under good tenv after
           (FlambdaTermLanguage.Apply_cont ac_m) e' ->
         ue_of X uacc' = ue_of X uacc ->
         Simplify.env.Upwards_acc.creation_dacc (ua_text X uacc')
         = Simplify.env.Upwards_acc.creation_dacc (ua_text X uacc) ->
         uacc_names X U uacc'
           (names ++ FlambdaBindersSpec.free_variables_of_expr e') ->
         Simplify.env.Upwards_acc.lifted_constants (ua_text X uacc')
         = Simplify.env.Upwards_acc.lifted_constants (ua_text X uacc)
         /\ Simplify.env.Upwards_acc.flow_result (ua_text X uacc')
            = Simplify.env.Upwards_acc.flow_result (ua_text X uacc) ->
         if_returns (after_rebuild re uacc') Q) ->
      if_returns
        (Simplify.Simplify_apply_cont_expr.rebuild_apply_cont args id ac
           uacc after_rebuild)
        Q.
