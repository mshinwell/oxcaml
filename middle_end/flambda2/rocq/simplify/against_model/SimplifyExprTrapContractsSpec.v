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


(* This file declares the contracts about the trap action of an [Apply_cont]
   on the way up of Simplify: one group, [traps], of four fields, each an
   unproved claim about the compiler. README.md explains the terms contract,
   reading and Rocq text of Simplify.

   The theorem [rebuild_apply_cont_trap] has the statement
   [rebuild_apply_cont_trap_statement] in SimplifyApplyContTrapSpec.v. It
   assumes [traps X] along with [cmaps X], [apply_conts X], [up_texts X] and
   [up_terms R X U]. It uses the machine of semantics/FlambdaSemanticsSpec.v,
   which goes by continuation names and does not execute trap actions; these
   claims say what Simplify does to the trap action of an application.

   The field [ac_trap_action] is word for word the field of that name of the
   group [switches_up] (SimplifySwitchUpContractsSpec.v). It is stated again
   so that the theorem need not assume the other claims and readings of that
   group.

   The form [runs_as_text] is explained in the head of
   SimplifyExprContractsSpec.v. *)

From Stdlib Require Import ZArith List.
From Simplify Require Import Port_monad Kit_laws.
Require Simplify.Simplify_common.
From Simplify.decl Require Apply_cont_expr Continuation Flambda
  Simplify_common Trap_action Upwards_acc.
From SimplifyAgainstModel Require Import FlambdaPortIntArithInvalidSpec.
From SimplifyAgainstModel Require Export SimplifyExprUpContractsSpec.
Import ListNotations.

Record traps (X : expr_readings) : Prop := {
  (* [clear_demoted_trap_action_and_patch_unused_exn_bucket] runs as its
     Rocq text, Simplify_common.v lines 491 to 550, which follows
     simplify/simplify_common.ml lines 376 to 417. *)
  text_sc_clear_demoted :
    forall (uacc : Simplify.decl.Upwards_acc.t)
      (ac : Simplify.decl.Apply_cont_expr.t),
      runs_as_text
        (Simplify.decl.Simplify_common
           .clear_demoted_trap_action_and_patch_unused_exn_bucket uacc ac)
        (fun a => a)
        (Simplify.Simplify_common
           .clear_demoted_trap_action_and_patch_unused_exn_bucket uacc ac);
  (* If [trap_action] returns, its result is the trap action in
     [ac_parts X ac]. Read: terms/apply_cont_expr.ml (trap_action). *)
  ac_trap_action :
    forall ac : Simplify.decl.Apply_cont_expr.t,
      if_returns (Simplify.decl.Flambda.Apply_cont.trap_action ac)
        (fun t => t = snd (ac_parts X ac));
  (* [clear_trap_action] keeps the continuation and the arguments and
     removes the trap action. Read: terms/apply_cont_expr.ml
     (clear_trap_action). *)
  ac_clear_trap_action :
    forall ac : Simplify.decl.Apply_cont_expr.t,
      if_returns (Simplify.decl.Flambda.Apply_cont.clear_trap_action ac)
        (fun ac' => ac_parts X ac' = (fst (ac_parts X ac), None));
  (* If [is_raise] returns [true], the trap action is a [Pop], with a raise
     kind or none, whose handler is the continuation that the application
     applies. Read: terms/apply_cont_expr.ml lines 158 to 161 (is_raise). *)
  ac_is_raise :
    forall ac : Simplify.decl.Apply_cont_expr.t,
      if_returns (Simplify.decl.Flambda.Apply_cont.is_raise ac)
        (fun b =>
           b = true ->
           exists (h : Simplify.decl.Continuation.t)
             (rk : option Simplify.decl.Trap_action.Raise_kind.t),
             snd (ac_parts X ac)
             = Some (Simplify.decl.Trap_action.Pop h rk)
             /\ h = fst (fst (ac_parts X ac)))
}.
