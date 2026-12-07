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


(* The theorem here, proved in SimplifyApplyContDropForwardProofs.v, is about
   [rebuild_apply_cont] (Simplify_apply_cont_expr.v) on an [Apply_cont] whose
   continuation has, in the upwards environment, both a shortcut and a
   rewrite whose mask selects the arguments to keep. README.md explains the
   terms reading, contract, model and Rocq text of Simplify. It joins the
   statements of SimplifyApplyContDropSpec.v and SimplifyApplyContForwardSpec.v
   without their premises of no shortcut and of no rewrite. For example,
   [rebuild_single_non_recursive_handler] (Simplify_let_cont_expr.v) can
   record such a rewrite, then such a shortcut with the parameters that the
   rewrite keeps, for a non-recursive [Let_cont] whose handler it rebuilt to
   one [Apply_cont]. Simplify keeps the arguments that the mask keeps
   (EB.rewrite_apply_cont), then puts the shortcut's application [target] in
   place, with those arguments for its parameters [params]
   (EB.apply_continuation_shortcuts).

   At an exit by the continuation of [ac_m], the answers pair [params] with the
   values that [mask] keeps, up to the shorter list; with these bindings the
   answer is the exit of [target], or [Fails] if one of its arguments has no
   value. Other exits are answered by [after]. The theorem assumes five groups
   of contracts and the premises below, among them that [after_rebuild] gives
   [Q] if it returns, for each rebuilt term with a reading [e'] that
   [rebuilt_under] (FlambdaModelExitsSpec.v) accepts as a rebuilding of [ac_m]
   under [good], [tenv] and these answers, and each accumulator with the upwards
   environment and creation accumulator of [uacc] and free names [names] and
   those of [e']. Then [rebuild_apply_cont] gives [Q] if it returns. *)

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

(* [ac] has the reading [ac_m], and [args] have readings that are canonical
   elements of the arguments of [ac_m] under [tenv] ([apply_cont_described]).
   The free names of [uacc] have the reading [names] ([uacc_names]). *)
(* CR mshinwell: this statement and those of
   [rebuild_ac_dropped_inlined_statement],
   [rebuild_apply_cont_dropping_statement],
   [rebuild_apply_cont_forwarded_statement],
   [rebuild_apply_cont_inlined_statement], [rebuild_apply_cont_trap_statement],
   [rebuild_apply_cont_up_statement], [rebuild_switch_kept_statement],
   [rebuild_switch_merged_statement], [rebuild_switch_stay_statement] and
   [rebuild_switch_up_statement] assume [ac_free_names] of [up_terms]
   (SimplifyExprUpContractsSpec.v), and [rebuild_switch_kept_statement],
   [rebuild_switch_merged_statement] and [rebuild_switch_stay_statement] assume
   also [ac_import_free_names] of [merges_up]
   (SimplifySwitchMergeContractsSpec.v); [simplify_block_set_binds_statement]
   and [simplify_mutable_load_binds_statement] assume [constant_is_constant] of
   [block_access] (SimplifyBlockAccessContractsSpec.v). The CRs at those fields
   say at which state each is false. Each of these statements should ask these
   claims only at the states that the compiler's calls reach, for example with
   [if_returns_ok] of SimplifyStatesSpec.v and an [ok] chosen to express that
   restriction. *)
Definition rebuild_ac_dropped_forwarded_statement : Prop :=
  forall (R : readings) (X : expr_readings) (U : up_readings)
    (W : rewrite_readings),
    cmaps X -> apply_conts X -> up_texts X -> up_terms R X U ->
    rewrites R X W ->
    forall (good : FlambdaTypingEnv.Typing_env.t ->
                   FlambdaValueSpec.static_env -> FlambdaSemanticsStateSpec.env ->
                   Prop)
      (tenv : FlambdaTypingEnv.Typing_env.t)
      (after : FlambdaModelExitsSpec.answers) (mask : list bool)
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
      (* CR-someday mshinwell: The next three premises leave out an
         [Apply_cont] with a trap action, a use that the specialisation map
         sends to another continuation, and a rewrite that adds parameters,
         uses one as an invariant, or records for a use extra arguments that
         are not empty or are invalid. *)
      FlambdaApplyContExpr.ac_trap_action ac_m = None ->
      specialised_to X U uacc (fst (fst (ac_parts X ac))) id = None ->
      rewrite_mask X W uacc (fst (fst (ac_parts X ac))) mask ->
      shortcut_to R X W uacc (fst (fst (ac_parts X ac))) params target ->
      (* CR-someday mshinwell: The next two premises leave out parameters
         that are not distinct, and a target whose continuation is inlined in
         place or unreachable. *)
      NoDup params ->
      target_stays X uacc target ->
      uacc_names X U uacc names ->
      (forall (re : Simplify.decl.Rebuilt_expr.t)
         (uacc' : Simplify.decl.Upwards_acc.t) (e' : FlambdaTermLanguage.expr),
         rebuilt_reads X re e' ->
         FlambdaModelExitsSpec.rebuilt_under good tenv
           (FlambdaModelExitsSpec.answers_dropping
              (FlambdaApplyContExpr.ac_continuation ac_m) (Some mask)
              (FlambdaModelExitsSpec.answers_forwarded
                 (FlambdaApplyContExpr.ac_continuation ac_m) params target after))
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
