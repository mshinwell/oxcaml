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

(* A normalisation that follows aliases into recursive continuation handlers.
   It is an equivalence.

   This file is to be reviewed: [follow_aliases_in_loops], which is
   extracted and run by the validation of
   middle_end/flambda2/tests/semantics/, and the statement.

   FlambdaAliasesSpec.follow_aliases replaces a variable bound by a [Let]
   to a [Simple] with what it is bound to, but not in the handlers of
   recursive continuations. Simplify does so there: it simplifies such a
   handler under the environment of its [Let_cont], with the parameters
   added at unknown types (simplify/simplify_let_cont_expr.ml,
   [simplify_single_recursive_handler]). An example is the bound of a
   [for] loop, which the front end binds to a variable before the loop.

   [follow_aliases_in_loops] updates the typing environment as
   [follow_aliases] does ([typing_env_under_let]), and goes on under a
   [Let_set_of_closures], forgetting what mentions the variables bound
   there. It changes only the handlers of recursive continuations: once
   the loops inside a handler are done, the handler is given to
   [follow_aliases] with what is known at its [Let_cont] less what mentions
   its parameters (FlambdaAliasesSpec.drop_vars), unless that changes
   whether it binds something static ([rewrite_code_body]).

   This is an equivalence although a handler may run many times: what is
   known at the [Let_cont] is about variables bound outside the handler,
   whose values do not change; the parameters, whose values may change,
   are forgotten.

   Outside those handlers the pass leaves each [Let] as it is, and what is
   known under it comes from its definition as written.

   middle_end/flambda2/rocq/README.md explains normalisation and equivalence.

   The proofs, which need no review, are in FlambdaLoopAliasesProofs.v. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaSemanticsSpec
  FlambdaNormaliseSpec.
From OxCamlFlambda2Types Require Import FlambdaTypesSpec FlambdaAliasesSpec.
Import ListNotations.

(* [tenv] is what is known at [e], as in [follow_aliases]. *)
Fixpoint follow_aliases_in_loops (tenv : typing_env) (e : expr) : expr :=
  match e with
  | Let x kind d body =>
    Let x kind d
      (follow_aliases_in_loops (typing_env_under_let tenv x d) body)
  | Let_set_of_closures xs decls slots body =>
    Let_set_of_closures xs decls slots
      (follow_aliases_in_loops (drop_vars xs tenv) body)
  | Let_static bindings body =>
    Let_static bindings (follow_aliases_in_loops tenv body)
  | Let_cont_non_recursive k h body =>
    Let_cont_non_recursive k (follow_aliases_in_loops_in_handler tenv h)
      (follow_aliases_in_loops tenv body)
  | Let_cont_recursive handlers body =>
    Let_cont_recursive
      (map (fun '(k, h) => (k, follow_aliases_in_loop tenv h)) handlers)
      (follow_aliases_in_loops tenv body)
  | Apply _ | Apply_cont _ | Switch _ _ | Invalid => e
  end
with follow_aliases_in_loops_in_handler (tenv : typing_env)
    (h : continuation_handler) : continuation_handler :=
  match h with
  | Handler params metadata handler =>
    Handler params metadata
      (follow_aliases_in_loops (drop_vars params tenv) handler)
  end
with follow_aliases_in_loop (tenv : typing_env) (h : continuation_handler)
    : continuation_handler :=
  match h with
  | Handler params metadata handler =>
    Handler params metadata
      (rewrite_code_body (follow_aliases (drop_vars params tenv))
         (follow_aliases_in_loops (drop_vars params tenv) handler))
  end.

Definition follow_aliases_in_loops_equivalent_statement : Prop :=
  ∀ e : expr, expr_equivalent e (follow_aliases_in_loops [] e).
