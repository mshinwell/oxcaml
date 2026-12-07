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


(* The theorem here, proved in SimplifyApplyContUpProofs.v, is about
   [rebuild_apply_cont] (Simplify_apply_cont_expr.v) on the way up of an
   [Apply_cont] whose continuation stays or is unreachable. README.md explains
   the terms reading, contract, model, Rocq text of Simplify, the way up,
   [if_returns] and [stays]. This file follows no file of the compiler.

   The theorem assumes four groups of contracts and the premises of the
   statement. By [apply_cont_described], [ac] has the model's [ac_m] as a
   reading and [args] have canonical elements of the arguments of [ac_m] under
   [tenv] as readings. The [Apply_cont] has no trap action, the specialisation
   map holds no continuation for the use [id], and the continuation either stays
   or is [unreachable]; an unreachable continuation has no shortcut, no rewrite
   and an [Invalid] entry. By [uacc_answers], at an exit by a continuation that
   stays, [after] permits only that the rebuilt term leaves as the term does,
   and at an exit by an unreachable one only [Fails]. By [uacc_names], the free
   names of [uacc] have [names] as a reading. Last, the theorem assumes that [Q]
   holds of any result of [after_rebuild] on a rebuilt term [re] and an
   accumulator [uacc'], where [re] has a reading [e'] that satisfies
   [rebuilt_under] for [ac_m] and [after] (FlambdaModelExitsSpec.v). This
   relates the endings of [e'] to the exits of [ac_m] from [good] starts under
   [tenv] in range and with closed static code. The accumulator [uacc'] has the
   upwards environment and creation accumulator of [uacc], and its free names
   have [names] and those of [e'] as a reading. Then [Q] holds of any result
   that [rebuild_apply_cont] returns. *)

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
From SimplifyAgainstModel Require Export SimplifyExprUpContractsSpec.
Import ListNotations.

Definition rebuild_apply_cont_up_statement : Prop :=
  forall (R : readings) (X : expr_readings) (U : up_readings),
    cmaps X -> apply_conts X -> up_texts X -> up_terms R X U ->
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
      (* CR-someday mshinwell: The next three premises leave out an
         [Apply_cont] with a trap action, a use that the specialisation map
         sends to another continuation, and a continuation with a shortcut, a
         rewrite of its arguments or a handler inlined in place. Simplify
         records a rewrite for every continuation whose [Let_cont] handler it
         rebuilds, so in a run of Simplify the premises can hold together only
         at an [Apply_cont] to the return or exception continuation of a
         function or of the unit. *)
      FlambdaApplyContExpr.ac_trap_action ac_m = None ->
      specialised_to X U uacc (fst (fst (ac_parts X ac))) id = None ->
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
