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

(* This pass removes unused [Let]s, including in recursive handlers.

   The normalisation [remove_unused_defined_lets_in_loops] drops a [Let]
   whose variable is not free in the rewritten body and whose defining
   expression [named_defined] accepts: a simple or a closure, of the kind of
   the [Let], that is sure to have a value. The result is equivalent to the
   input. The README.md of middle_end/flambda2/rocq/ explains the terms
   normalisation, equivalent and the term after.

   This file is to be reviewed: [remove_unused_defined_lets_in_loops],
   which is extracted and run by the validation of
   middle_end/flambda2/tests/semantics/, and the statement.

   It is [remove_unused_defined_lets] (FlambdaNormaliseSpec.v) made to go
   into recursive handlers too. In a handler, the variables in scope are
   those at the [Let_cont] and the parameters of the handler, each at the
   kind that the handler gives it ([params_in_scope]).

   When every application of a continuation gives a parameter the same
   value, Simplify can remove the parameter and bind its name at the start
   of the handler. The name may then be unused. In
   simplify/flow/control_flow_graph.ml,
   [minimize_extra_args_for_one_continuation] computes [lets_to_introduce];
   simplify/simplify_let_cont_expr.ml adds the bindings to the handler.

   The proofs are in FlambdaLoopLetsProofs.v. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaSemanticsSpec
  FlambdaNormaliseSpec.
Import ListNotations.

Fixpoint remove_unused_defined_lets_in_loops (kinds : kinds_in_scope)
    (e : expr) : expr :=
  match e with
  | Let x kind d body =>
    let body' :=
      remove_unused_defined_lets_in_loops ((x, kind) :: kinds) body
    in
    if named_defined kinds kind d && negb (var_free_b x body')
    then body'
    else Let x kind d body'
  | Let_set_of_closures xs decls slots body =>
    Let_set_of_closures xs decls slots
      (remove_unused_defined_lets_in_loops
         (params_in_scope xs (map (fun _ => Value) xs) kinds) body)
  | Let_static bindings body =>
    Let_static bindings (remove_unused_defined_lets_in_loops kinds body)
  | Let_cont_non_recursive k h body =>
    Let_cont_non_recursive k
      (remove_unused_defined_lets_in_handler kinds h)
      (remove_unused_defined_lets_in_loops kinds body)
  | Let_cont_recursive handlers body =>
    Let_cont_recursive
      (map (fun '(k, h) => (k, remove_unused_defined_lets_in_handler kinds h))
         handlers)
      (remove_unused_defined_lets_in_loops kinds body)
  | Apply _ | Apply_cont _ | Switch _ _ | Invalid => e
  end
with remove_unused_defined_lets_in_handler (kinds : kinds_in_scope)
    (h : continuation_handler) : continuation_handler :=
  match h with
  | Handler params metadata handler =>
    Handler params metadata
      (remove_unused_defined_lets_in_loops
         (params_in_scope params (hm_params_kinds metadata) kinds) handler)
  end.

Definition remove_unused_defined_lets_in_loops_equivalent_statement : Prop :=
  ∀ e : expr, expr_equivalent e (remove_unused_defined_lets_in_loops [] e).
