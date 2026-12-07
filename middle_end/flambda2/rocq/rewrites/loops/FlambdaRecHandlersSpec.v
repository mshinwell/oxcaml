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

(* This file applies rewrites to recursive continuation handlers.

   This file is to be reviewed: [rewrite_rec_handlers], which is
   extracted and run by the validation of
   middle_end/flambda2/tests/semantics/, and the two statements.

   In simplify/simplify_let_cont_expr.ml, [simplify_handlers] handles the
   [Recursive] case through [simplify_recursive_handlers]. For each
   reachable handler, [simplify_single_recursive_handler] adds its
   parameters at unknown types and simplifies its body.

   [rewrite_rec_handlers f] applies [f] to every handler of a recursive
   continuation, the inner ones first. It gives [f] the handler body
   alone, without the enclosing environment. The traversal skips code
   bodies; [rewrite_code] (FlambdaNormaliseSpec.v) can apply it there.

   The statements assume that [f] refines, or is an equivalence, under all
   environments, as a handler runs under environments that are not those
   of its definition. After rewriting nested handlers, [rewrite_code_body]
   keeps the result of [f] only if it preserves whether the body binds
   something static (FlambdaSemanticsStateSpec.binds_statics). A recursive
   [Let_cont] is undefined if any of its handlers binds something static.

   The README.md of middle_end/flambda2/rocq/ explains the terms refines,
   equivalent and under all environments. The proofs are in
   FlambdaRecHandlersProofs.v. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaSemanticsSpec
  FlambdaNormaliseSpec.
Import ListNotations.

(* [f] applied to the handler of every recursive continuation. In a
   handler that has a recursive [Let_cont] of its own, the handlers of
   that one are rewritten first. *)
Fixpoint rewrite_rec_handlers (f : expr -> expr) (e : expr) : expr :=
  match e with
  | Let x kind d body => Let x kind d (rewrite_rec_handlers f body)
  | Let_set_of_closures xs decls slots body =>
    Let_set_of_closures xs decls slots (rewrite_rec_handlers f body)
  | Let_static bindings body =>
    Let_static bindings (rewrite_rec_handlers f body)
  | Let_cont_non_recursive k h body =>
    Let_cont_non_recursive k (rewrite_rec_handlers_in_handler f h)
      (rewrite_rec_handlers f body)
  | Let_cont_recursive handlers body =>
    Let_cont_recursive
      (map (fun '(k, h) => (k, rewrite_rec_handler f h)) handlers)
      (rewrite_rec_handlers f body)
  | Apply _ | Apply_cont _ | Switch _ _ | Invalid => e
  end
with rewrite_rec_handlers_in_handler (f : expr -> expr)
    (h : continuation_handler) : continuation_handler :=
  match h with
  | Handler params metadata handler =>
    Handler params metadata (rewrite_rec_handlers f handler)
  end
with rewrite_rec_handler (f : expr -> expr) (h : continuation_handler)
    : continuation_handler :=
  match h with
  | Handler params metadata handler =>
    Handler params metadata
      (rewrite_code_body f (rewrite_rec_handlers f handler))
  end.

(* A rewrite that refines, or is an equivalence, under all environments
   is one when applied to the handlers of recursive continuations. *)
Definition rewrite_rec_handlers_refines_statement : Prop :=
  ∀ f : expr -> expr,
    (∀ e : expr, expr_refines e (f e)) ->
    ∀ e : expr, expr_refines e (rewrite_rec_handlers f e).

Definition rewrite_rec_handlers_equivalent_statement : Prop :=
  ∀ f : expr -> expr,
    (∀ e : expr, expr_equivalent e (f e)) ->
    ∀ e : expr, expr_equivalent e (rewrite_rec_handlers f e).
