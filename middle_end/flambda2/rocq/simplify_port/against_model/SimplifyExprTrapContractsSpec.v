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


(* THE CONTRACTS OF A TRAP ACTION on the way up of an [Apply_cont]: the
   claims about the compiler that the theorem of SimplifyApplyContTrapSpec.v
   takes beyond the groups of the first unit of the way up, under the
   readings of SimplifyExprReadingsSpec.v and SimplifyExprUpReadingsSpec.v.
   THE THEOREM OF SimplifyApplyContTrapSpec.v USES THE MACHINE OF
   semantics/FlambdaSemanticsSpec.v, WHICH GOES BY CONTINUATION NAMES,
   DOES NOT EXECUTE TRAP ACTIONS AND HAS NO STACK OF EXCEPTION HANDLERS:
   these claims say what Simplify does to the trap action of an
   application. THE MODEL ALSO HAS A MACHINE WITH A STACK OF EXCEPTION
   HANDLERS AND CALLS (wellformed/FlambdaTrapSpec.v). The theorem
   [stack_agrees] (wellformed/FlambdaTrapProofs.v,
   [stack_agrees_statement]) equates the behaviours of the two machines
   for an expression whose binders are distinct ([binders_distinct]) and
   that passes [traps_well_formed]: it starts with empty variable,
   continuation and static environments, an empty heap and [no_reads],
   and the stack machine initially has the unit's exception handler
   installed. This relates the two model machines, not the backend's
   generated code. THAT THEOREM ABOUT SIMPLIFY DOES NOT ESTABLISH THOSE
   TWO CHECKS FOR THE REBUILT UNIT; ITS NAME-BASED GUARANTEE ALONE DOES
   NOT SHOW THAT THE TRAP ACTION KEPT OR CLEARED IS CORRECT FOR THE
   STACK MACHINE. ONE NEW GROUP, [traps], of 4 fields. It changes no
   other group.

   ONE FIELD IS STATED TWICE: [ac_trap_action] is word for word the field
   of that name of the group [switches_up]
   (SimplifySwitchUpContractsSpec.v). It cannot be taken from there
   without that whole group, whose other claims and readings the
   theorem does not use; one claim, written in two records.

   WHAT WAS TESTED: the 4 fields were run by a test outside this tree
   (the compiler's functions, and the extracted text of
   [clear_demoted_trap_action_and_patch_unused_exn_bucket] word for
   word, on a 64-bit target), and none fails as stated. ONE WAS FALSE
   IN ITS FIRST FORM: [ac_is_raise] said [true] only of a [Pop] with a
   raise kind, and [is_raise] answers [true] of a [Pop] without one; it
   is stated again from the test and the text, and each field says what
   was run.

   A CONTRACT IS ASSUMED, NOT PROVED. The form [runs_as_text] and what
   can make a claim of a text false are in the head of
   SimplifyExprContractsSpec.v. LIMITS: those of
   SimplifyContractsSpec.v. *)

From Stdlib Require Import ZArith List.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.Simplify_common.
From SimplifyPort.decl Require Apply_cont_expr Continuation Flambda
  Simplify_common Trap_action Upwards_acc.
From SimplifyPortAgainstModel Require Import FlambdaPortIntArithInvalidSpec.
From SimplifyPortAgainstModel Require Export SimplifyExprUpContractsSpec.
Import ListNotations.

Record traps (X : expr_readings) : Prop := {
  (* [clear_demoted_trap_action_and_patch_unused_exn_bucket] runs as its
     text. *)
  (* ASSUMED. Text: Simplify_common.v 491 to 550; the original:
     simplify/simplify_common.ml 376 to 417. MAY FAIL IF the text no
     longer follows the original. Tested outside this tree, against
     the extracted text: 24048 inputs, none against it; in 144 of them
     the function does not return (a raise with no argument), and the
     text does not either, with the same outcome. *)
  text_sc_clear_demoted :
    forall (uacc : SimplifyPort.decl.Upwards_acc.t)
      (ac : SimplifyPort.decl.Apply_cont_expr.t),
      runs_as_text
        (SimplifyPort.decl.Simplify_common
           .clear_demoted_trap_action_and_patch_unused_exn_bucket uacc ac)
        (fun a => a)
        (SimplifyPort.Simplify_common
           .clear_demoted_trap_action_and_patch_unused_exn_bucket uacc ac);
  (* [trap_action] answers the trap action of the parts. *)
  (* ASSUMED. Read: terms/apply_cont_expr.ml (trap_action). The field of
     that name of [switches_up]. Tested outside this tree: 672 inputs,
     none against it (the run serves both groups). *)
  ac_trap_action :
    forall ac : SimplifyPort.decl.Apply_cont_expr.t,
      if_returns (SimplifyPort.decl.Flambda.Apply_cont.trap_action ac)
        (fun t => t = snd (ac_parts X ac));
  (* [clear_trap_action] keeps the continuation and the arguments and
     has no trap action. *)
  (* ASSUMED. Read: terms/apply_cont_expr.ml (clear_trap_action).
     Tested outside this tree: 672 inputs, none against it. *)
  ac_clear_trap_action :
    forall ac : SimplifyPort.decl.Apply_cont_expr.t,
      if_returns (SimplifyPort.decl.Flambda.Apply_cont.clear_trap_action ac)
        (fun ac' => ac_parts X ac' = (fst (ac_parts X ac), None));
  (* [is_raise] answers [true] only of a [Pop] of the handler that the
     application applies; the raise kind is not looked at. *)
  (* ASSUMED. Read: terms/apply_cont_expr.ml 158 to 161 (is_raise).
     Tested outside this tree: 672 inputs. ITS FIRST FORM WAS FALSE in
     28 of them ([true] only of a [Pop] with a raise kind); [is_raise]
     answered [true] in 112, each a [Pop] of the handler that the
     application applies, with a raise kind or not, so the form stated
     here holds on the 672. *)
  ac_is_raise :
    forall ac : SimplifyPort.decl.Apply_cont_expr.t,
      if_returns (SimplifyPort.decl.Flambda.Apply_cont.is_raise ac)
        (fun b =>
           b = true ->
           exists (h : SimplifyPort.decl.Continuation.t)
             (rk : option SimplifyPort.decl.Trap_action.Raise_kind.t),
             snd (ac_parts X ac)
             = Some (SimplifyPort.decl.Trap_action.Pop h rk)
             /\ h = fst (fst (ac_parts X ac)))
}.
