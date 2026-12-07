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


(* The theorem here, proved in SimplifyApplyContTrapProofs.v, is about
   [rebuild_apply_cont] of Simplify_apply_cont_expr.v at an [Apply_cont] that
   may have a trap action, which Simplify keeps, or clears where its handler
   is not in the upwards environment or was demoted
   ([clear_demoted_trap_action]). The semantics used here
   (semantics/FlambdaSemanticsSpec.v) goes by continuation names and does not
   execute trap actions. README.md explains the terms reading, contract, model
   and Rocq text of Simplify. This file follows no file of the compiler.

   The theorem assumes five groups of contracts, [traps] among them, and the
   premises of the statement. By [apply_cont_described], [ac] has the model's
   [ac_m] as a reading and [args] have canonical elements of the arguments of
   [ac_m] under [tenv] as readings. The application is assumed not to be a
   raise in the sense of [Apply_cont.is_raise], so [patch_unused_exn_bucket]
   does nothing. By [uacc_answers], [after] permits only the same exit for a
   continuation that stays. For a continuation with an [Invalid] entry and no
   shortcut or rewrite, it permits only [Fails]. By [uacc_names], the free
   names of [uacc] have [names] as a reading. Last, take a rebuilt term [re]
   with a reading [e'], where [rebuilt_under] (FlambdaModelExitsSpec.v) holds
   of [ac_m] and [e'] under [tenv] and [after], and an accumulator [uacc']
   with the upwards environment and creation accumulator of [uacc], whose free
   names have [names] and those of [e'] as a reading. The theorem assumes that
   if [after_rebuild] returns on [re] and [uacc'], [Q] holds of its result.
   Under all these premises, [Q] holds of any result that [rebuild_apply_cont]
   returns. *)

From Stdlib Require Import ZArith List.
From OxCamlFlambda2 Require FlambdaTermLanguage FlambdaBindersSpec FlambdaValueSpec
  FlambdaSemanticsSpec.
From OxCamlFlambda2Types Require FlambdaTypingEnv.
From Simplify Require Import Port_monad Kit_laws.
Require Simplify.Simplify_apply_cont_expr.
Require Simplify.env.Upwards_acc.
From Simplify.decl Require Apply_cont_expr Apply_cont_rewrite_id
  Continuation Rebuilt_expr Simple Simplify_common Trap_action Upwards_acc.
From SimplifyAgainstModel Require FlambdaModelExitsSpec.
From SimplifyAgainstModel Require Export SimplifyExprTrapContractsSpec.
Import ListNotations.

Definition rebuild_apply_cont_trap_statement : Prop :=
  forall (R : readings) (X : expr_readings) (U : up_readings),
    cmaps X -> apply_conts X -> up_texts X -> up_terms R X U -> traps X ->
    forall (good : FlambdaTypingEnv.Typing_env.t ->
                   FlambdaValueSpec.static_env -> FlambdaSemanticsStateSpec.env ->
                   Prop)
      (tenv : FlambdaTypingEnv.Typing_env.t)
      (after : FlambdaModelExitsSpec.answers)
      (names : list FlambdaIdentifiers.variable) (ac_m : FlambdaApplyContExpr.apply_cont)
      (ac : Simplify.decl.Apply_cont_expr.t)
      (args : list Simplify.decl.Simple.t)
      (id : Simplify.decl.Apply_cont_rewrite_id.t)
      (uacc : Simplify.decl.Upwards_acc.t)
      (after_rebuild : Simplify.decl.Simplify_common.after_rebuild)
      (Q : Simplify.decl.Rebuilt_expr.t * Simplify.decl.Upwards_acc.t
           -> Prop),
      apply_cont_described R X tenv ac_m ac args ->
      (* CR-someday mshinwell: This premise leaves out a raise: an application
         whose trap action is a [Pop] of the handler that it applies. *)
      (forall (h : Simplify.decl.Continuation.t)
         (rk : option Simplify.decl.Trap_action.Raise_kind.t),
         snd (ac_parts X ac) = Some (Simplify.decl.Trap_action.Pop h rk)
         -> h <> fst (fst (ac_parts X ac))) ->
      (* CR-someday mshinwell: This premise leaves out a use that the
         specialisation map sends to another continuation. *)
      specialised_to X U uacc (fst (fst (ac_parts X ac))) id = None ->
      (* CR-someday mshinwell: This premise leaves out a continuation with a
         shortcut, with a rewrite of its arguments, or whose handler is
         inlined in place. Simplify records a rewrite for every continuation
         whose [Let_cont] handler it rebuilds ([add_apply_cont_rewrite] in
         Simplify_let_cont_expr.v), so on compiler runs this premise can hold
         only for the return or exception continuation of a function or of
         the unit. *)
      stays X uacc (fst (fst (ac_parts X ac)))
      \/ unreachable X uacc (fst (fst (ac_parts X ac))) ->
      uacc_answers X uacc after ->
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
         if_returns (after_rebuild re uacc') Q) ->
      if_returns
        (Simplify.Simplify_apply_cont_expr.rebuild_apply_cont args id ac
           uacc after_rebuild)
        Q.
