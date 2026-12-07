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

(* A pass that removes unused [Let]s from the bodies of code is an equivalence.

   This file is to be reviewed: [code_in_scope] and
   [remove_unused_defined_lets_in_code], which is extracted and run by
   the validation of middle_end/flambda2/tests/semantics/, and the
   statement.

   [remove_unused_defined_lets_in_code] applies
   FlambdaLoopLetsSpec.remove_unused_defined_lets_in_loops, with the
   variables of [code_in_scope] in scope, to the body of each piece of
   code that a term binds outside other code. That pass removes a [Let]
   whose variable the rewritten body does not use, where [named_defined]
   shows that its defining expression has a value of the kind of the [Let].

   Run on the body alone, as in FlambdaValidateSpec.normalise_expr_after,
   that pass has no variable in scope and keeps a [Let] of a parameter of
   the code. Simplify leaves such [Let]s where it makes a loop of a
   function (loopify): it binds each parameter of the loop that every
   self tail call passes on unchanged to the parameter of the code.

   The body of code runs only at a call (FlambdaSemanticsCallSpec.call_code),
   which binds [my_closure] to the closure called if the code says that
   it uses [my_closure]. The call is undefined if the body binds
   something static or if the arguments do not have the kinds of the
   arity of the code with its unboxed products flattened ([unarize]).
   The pass keeps every static binding.

   The README.md of middle_end/flambda2/rocq/ explains the terms used here.
   The proofs are in FlambdaCodeLetsProofs.v, which needs no review. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaCode
  FlambdaSemanticsSpec
  FlambdaNormaliseSpec FlambdaLoopLetsSpec.
Import ListNotations.

(* The variables in scope at the start of the body of code, each with
   the kind of the value that a call binds it to: the parameters, and
   [my_closure] where the code says that it is used. *)
Definition code_in_scope (params : list variable) (my_closure : variable)
    (metadata : code_metadata) : kinds_in_scope :=
  params_in_scope params (unarize (cm_params_arity metadata))
    (my_closure_bound (cm_is_my_closure_used metadata) my_closure Value).

Definition remove_unused_defined_lets_in_binding (binding : static_binding)
    : static_binding :=
  match binding with
  | Bind_code id (Code params my_closure ret exn metadata body) =>
    Bind_code id
      (Code params my_closure ret exn metadata
         (remove_unused_defined_lets_in_loops
            (code_in_scope params my_closure metadata) body))
  | Bind_deleted_code _ | Bind_symbol _ _ => binding
  end.

Fixpoint remove_unused_defined_lets_in_code (e : expr) : expr :=
  match e with
  | Let x kind d body => Let x kind d (remove_unused_defined_lets_in_code body)
  | Let_set_of_closures xs decls slots body =>
    Let_set_of_closures xs decls slots (remove_unused_defined_lets_in_code body)
  | Let_static bindings body =>
    Let_static (map remove_unused_defined_lets_in_binding bindings)
      (remove_unused_defined_lets_in_code body)
  | Let_cont_non_recursive k h body =>
    Let_cont_non_recursive k (remove_unused_defined_lets_in_code_handler h)
      (remove_unused_defined_lets_in_code body)
  | Let_cont_recursive handlers body =>
    Let_cont_recursive
      (map (fun '(k, h) => (k, remove_unused_defined_lets_in_code_handler h))
         handlers)
      (remove_unused_defined_lets_in_code body)
  | Apply _ | Apply_cont _ | Switch _ _ | Invalid => e
  end
with remove_unused_defined_lets_in_code_handler (h : continuation_handler)
    : continuation_handler :=
  match h with
  | Handler params metadata handler =>
    Handler params metadata (remove_unused_defined_lets_in_code handler)
  end.

Definition remove_unused_defined_lets_in_code_equivalent_statement : Prop :=
  ∀ e : expr, expr_equivalent e (remove_unused_defined_lets_in_code e).
