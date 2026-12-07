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

(* Rewriting the bodies of code using what the code states of its parameters.

   This file is to be reviewed: [rewrite_code_stated], which the
   validation applies (the rounds
   FlambdaValidateSpec.first_phase_round, tidy_before_round and
   tidy_after_round; the tool of middle_end/flambda2/tests/semantics/
   runs the extraction of the validation), and the two statements.

   [rewrite_code] (FlambdaNormaliseSpec.v) gives a rewrite only the body
   of each piece of code, so a rewrite that asks what a variable is
   stated to be ([is_stated], FlambdaStatedScopeSpec.v; decision D25)
   knows nothing of the parameters of the code. [rewrite_code_stated g]
   is [rewrite_code] for a rewrite [g] that takes what is known of the
   variables in scope ([stated_in_scope]): at the body of code it gives
   [g] the subkinds that the code states of its parameters and, if the
   code uses its closure variable, that the closure is not null
   ([code_stated]). Nothing is given of the variables bound around the
   [Let_static]: none of them is in scope in code. Like [rewrite_code],
   it leaves a body alone where [g] would change whether the body binds
   something static ([rewrite_code_body]).

   What is given holds where the body runs: before it enters the body,
   [call_code] (FlambdaSemanticsCallSpec.v) checks the arguments against the
   stated subkinds, and when the code uses its closure variable,
   [shape_of_call] supplies a callee that is not null. See
   [code_stated_hold_statement] in FlambdaStatedScopeSpec.v.

   The README.md of middle_end/flambda2/rocq/ explains the terms
   refinement, equivalent and under all environments. The proofs are in
   FlambdaCodeStatedProofs.v, which needs no review. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaKind FlambdaTermLanguage
  FlambdaSemanticsSpec FlambdaNormaliseSpec FlambdaStatedScopeSpec.
Import ListNotations.

(* Applies [g], given what the code states, to the body of the code that
   a binding binds. *)
Definition rewrite_code_stated_in_binding
    (g : stated_in_scope -> expr -> expr) (binding : static_binding)
    : static_binding :=
  match binding with
  | Bind_code id (Code params my_closure ret exn metadata body) =>
    Bind_code id
      (Code params my_closure ret exn metadata
         (rewrite_code_body (g (code_stated params my_closure metadata))
            body))
  | Bind_deleted_code _ | Bind_symbol _ _ => binding
  end.

(* Applies [rewrite_code_stated_in_binding] to each static binding that
   it meets in the term and in the handlers of its continuations. It does
   not enter the bodies of code. *)
Fixpoint rewrite_code_stated (g : stated_in_scope -> expr -> expr)
    (e : expr) {struct e} : expr :=
  match e with
  | Let x kind d body => Let x kind d (rewrite_code_stated g body)
  | Let_set_of_closures xs decls slots body =>
    Let_set_of_closures xs decls slots (rewrite_code_stated g body)
  | Let_static bindings body =>
    Let_static (map (rewrite_code_stated_in_binding g) bindings)
      (rewrite_code_stated g body)
  | Let_cont_non_recursive k h body =>
    Let_cont_non_recursive k (rewrite_code_stated_in_handler g h)
      (rewrite_code_stated g body)
  | Let_cont_recursive handlers body =>
    Let_cont_recursive
      (map (fun '(k, h) => (k, rewrite_code_stated_in_handler g h)) handlers)
      (rewrite_code_stated g body)
  | Apply _ | Apply_cont _ | Switch _ _ | Invalid => e
  end
with rewrite_code_stated_in_handler (g : stated_in_scope -> expr -> expr)
    (h : continuation_handler) {struct h} : continuation_handler :=
  match h with
  | Handler params metadata handler =>
    Handler params metadata (rewrite_code_stated g handler)
  end.

(* If, for every [S], [g S] gives a term that refines its input in every
   state in which each variable bound both by the state and by [S] has a
   value of the subkind that [S] gives it ([stated_hold]), then
   [rewrite_code_stated g] refines its input under all environments. *)
Definition rewrite_code_stated_refines_statement : Prop :=
  ∀ g : stated_in_scope -> expr -> expr,
    (∀ (S : stated_in_scope) (e : expr) (vars : env) (conts : cont_env)
       (statics : static_env) (hp : heap) (rd : read_record),
       stated_hold statics S vars ->
       refines (State e vars conts statics hp rd)
         (State (g S e) vars conts statics hp rd)) ->
    ∀ e : expr, expr_refines e (rewrite_code_stated g e).

(* The same with equivalence in place of refinement. *)
Definition rewrite_code_stated_equivalent_statement : Prop :=
  ∀ g : stated_in_scope -> expr -> expr,
    (∀ (S : stated_in_scope) (e : expr) (vars : env) (conts : cont_env)
       (statics : static_env) (hp : heap) (rd : read_record),
       stated_hold statics S vars ->
       equivalent (State e vars conts statics hp rd)
         (State (g S e) vars conts statics hp rd)) ->
    ∀ e : expr, expr_equivalent e (rewrite_code_stated g e).
