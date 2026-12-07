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

(* Moving the binding of a continuation down, towards its uses.

   This file is to be reviewed: [sink_conts_to_uses] and [sink_to_use],
   which are extracted and run by the validation of
   middle_end/flambda2/tests/semantics/, and the statement.

   The validation compares the bindings of two terms in their order, but the
   two terms of a unit may bind a continuation at different places among the
   [Let]s around it. The front end binds the continuation that a call returns
   to before the arguments of the call are computed; where Simplify changes its
   parameter, it binds at the call a new continuation that applies the old one
   (simplify/simplify_apply_expr.ml, the case [New_wrapper] of
   [Expr_builder.rewrite_fixed_arity_continuation]).

   The normalisation [sink_conts_to_uses] is applied to both terms. It moves a
   non-recursive [Let_cont] down past the bindings under it, or into the
   handler of a non-recursive [Let_cont] under it, where the tests of
   [sink_to_use] allow. The tests of freedom ([var_free_in_handler_b],
   [cont_free_b]) may say that a name is free when it is not, never the
   reverse, so a binding may stop higher than it need. A move takes the handler
   as it is and removes nothing, so the pass is an equivalence
   ([sink_conts_to_uses_equivalent_statement]). It does not enter the handlers
   of recursive continuations nor the bodies of code: [rewrite_rec_handlers]
   and [rewrite_code] take it there.

   The validation applies the pass once, after the rounds of normalisation and
   before the rounds of tidying ([placed], FlambdaValidateSpec.v), because some
   rewrites of a normalisation round look at where a continuation is bound.
   README.md of middle_end/flambda2/rocq/ explains the terms used here. The
   proofs, in FlambdaSinkUsesProofs.v, need no review. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaSemanticsSpec
  FlambdaNormaliseSpec FlambdaUnusedContsSpec FlambdaSinkContsSpec.
Import ListNotations.

(* [sink_to_use k h body] is [Let_cont_non_recursive k h body] with the binding
   of [k] moved down where its tests allow: they keep the move from capturing a
   name or putting a use of [k] out of its scope. It stops above the first
   thing that it can neither pass nor enter. *)
Fixpoint sink_to_use (k : continuation) (h : continuation_handler)
    (body : expr) : expr :=
  match body with
  | Let x kind d rest =>
    if var_free_in_handler_b x h then Let_cont_non_recursive k h body
    else Let x kind d (sink_to_use k h rest)
  | Let_set_of_closures xs decls slots rest =>
    if existsb (fun x => var_free_in_handler_b x h) xs
    then Let_cont_non_recursive k h body
    else Let_set_of_closures xs decls slots (sink_to_use k h rest)
  | Let_static bindings rest => Let_static bindings (sink_to_use k h rest)
  | Let_cont_non_recursive k' (Handler params' metadata' handler') rest =>
    if negb (Pos.eqb k k')
       && negb (cont_free_b k handler')
       && negb (cont_free_in_handler_b k' h)
    then
      Let_cont_non_recursive k' (Handler params' metadata' handler')
        (sink_to_use k h rest)
    else if
      negb (cont_free_b k rest)
      && negb (cont_free_in_handler_b k h)
      && params_not_free params' h
    then
      Let_cont_non_recursive k'
        (Handler params' metadata' (sink_to_use k h handler')) rest
    else Let_cont_non_recursive k h body
  | Let_cont_recursive _ _ | Apply _ | Apply_cont _ | Switch _ _ | Invalid =>
    Let_cont_non_recursive k h body
  end.

(* At a non-recursive [Let_cont], [sink_conts_to_uses] rewrites the handler and
   the body before it tries to move the binding down. *)
Fixpoint sink_conts_to_uses (e : expr) : expr :=
  match e with
  | Let x kind d body => Let x kind d (sink_conts_to_uses body)
  | Let_set_of_closures xs decls slots body =>
    Let_set_of_closures xs decls slots (sink_conts_to_uses body)
  | Let_static bindings body =>
    Let_static bindings (sink_conts_to_uses body)
  | Let_cont_non_recursive k (Handler params metadata handler) body =>
    sink_to_use k (Handler params metadata (sink_conts_to_uses handler))
      (sink_conts_to_uses body)
  | Let_cont_recursive handlers body =>
    Let_cont_recursive handlers (sink_conts_to_uses body)
  | Apply _ | Apply_cont _ | Switch _ _ | Invalid => e
  end.

Definition sink_conts_to_uses_equivalent_statement : Prop :=
  ∀ e : expr, expr_equivalent e (sink_conts_to_uses e).
