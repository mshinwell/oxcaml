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

(* Shortcutting the arms of a [Switch] is a normalisation and an equivalence.

   This file is to be reviewed: [shortcut_switches] and what it is made
   of, which are extracted and run by the validation of
   middle_end/flambda2/tests/semantics/, and the statement.

   For a shortcut through a handler consisting of one [Apply_cont],
   Simplify records the target and arguments of that application
   (simplify/simplify_let_cont_expr.ml, [Shortcut_to],
   [Upwards_env.add_continuation_shortcut]). At each use it substitutes the
   arguments of the use for the handler's parameters
   (simplify/continuation_shortcut.ml, [apply]).

   [shortcut_switches] handles the case where a [Let_cont] binds a
   continuation of no parameters whose handler is one [Apply_cont], and the
   body of the [Let_cont] is a [Switch]: each arm that applies the
   continuation to no arguments becomes that [Apply_cont], and the [Let_cont]
   goes if no arm still names it ([arms_apply]). Like Simplify, the pass
   makes no shortcut through an exception handler or through a handler whose
   [Apply_cont] has a trap action. It leaves an arm with a trap action of its
   own unchanged. A goto arm in Simplify does take an [Apply_cont] with its
   trap action (simplify/simplify_switch_expr.ml, [rebuild_arm]); in the
   model [forward_applications] (FlambdaForwardSpec.v) does that.
   [sink_let_conts] and [inline_tail_conts] must come before this pass in a
   round, since Simplify makes no shortcut to a continuation that it inlines
   (simplify/simplify_apply_cont_expr.ml, the comment in
   [rebuild_apply_cont]).

   The proofs are in FlambdaShortcutProofs.v. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaSemanticsSpec
  FlambdaNormaliseSpec.
Import ListNotations.

(* An arm that applies [k] to no arguments and has no trap action keeps its
   label and takes [target] as its action. *)
Definition shortcut_arm (k : continuation) (target : apply_cont)
    (arm : Z * apply_cont) : Z * apply_cont :=
  match ac_args (snd arm) with
  | [] =>
    if Pos.eqb (ac_continuation (snd arm)) k && no_trap_action (snd arm)
    then (fst arm, target)
    else arm
  | _ :: _ => arm
  end.

(* The handler's [Apply_cont] must not apply [k], which in the handler is
   another continuation. A handler with no parameters and a nonempty list
   of kinds never runs ([apply_cont_value]): an arm to it is undefined. *)
Definition shortcut_switch (k : continuation) (h : continuation_handler)
    (body : expr) : expr :=
  match h, body with
  | Handler [] metadata (Apply_cont target), Switch scrutinee arms =>
    match hm_params_kinds metadata with
    | [] =>
      if Pos.eqb (ac_continuation target) k
         || hm_is_exn_handler metadata
         || negb (no_trap_action target)
      then Let_cont_non_recursive k h body
      else
        let arms := map (shortcut_arm k target) arms in
        if arms_apply k arms
        then Let_cont_non_recursive k h (Switch scrutinee arms)
        else Switch scrutinee arms
    | _ :: _ => Let_cont_non_recursive k h body
    end
  | _, _ => Let_cont_non_recursive k h body
  end.

Fixpoint shortcut_switches (e : expr) : expr :=
  match e with
  | Let x kind d body => Let x kind d (shortcut_switches body)
  | Let_set_of_closures xs decls slots body =>
    Let_set_of_closures xs decls slots (shortcut_switches body)
  | Let_static bindings body => Let_static bindings (shortcut_switches body)
  | Let_cont_non_recursive k (Handler params metadata handler) body =>
    shortcut_switch k (Handler params metadata (shortcut_switches handler))
      (shortcut_switches body)
  | Let_cont_recursive handlers body =>
    Let_cont_recursive handlers (shortcut_switches body)
  | Apply _ | Apply_cont _ | Switch _ _ | Invalid => e
  end.

Definition shortcut_switches_equivalent_statement : Prop :=
  ∀ e : expr, expr_equivalent e (shortcut_switches e).
