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

(* Rewriting recursive handlers with the subkinds of variables in scope.
   This lets a rewrite that tests what a variable is known to be work
   inside a loop.

   This file is to be reviewed: [rewrite_rec_handlers_stated], which the
   validation applies in the rounds [arms_code_before_stated],
   [tidy_code_before_stated] and [tidy_code_after_stated]
   (FlambdaValidateSpec.v), and the two statements.

   What is known of a variable is a subkind of its value
   ([stated_in_scope], FlambdaStatedScopeSpec.v). Where a handler is
   applied, the machine tests each argument against the subkind that the
   handler states of its parameter (decision D25, at parameters), so a
   rewrite that removes a parameter and its test asks that the argument
   is known to be of that subkind. Given the handler alone, as by
   [rewrite_rec_handlers] (FlambdaRecHandlersSpec.v), it knows nothing
   of the parameters of the loop or of the variables bound around it.

   [rewrite_rec_handlers_stated f S] goes down the term from [S], adding
   the subkind of what a [Let] binds ([stated_of_named]) and what a
   handler states of its parameters ([params_stated]). At the handler of
   a recursive continuation it rewrites the recursive handlers inside,
   then applies [f], given what is known there, to the result. Where [f]
   changes whether the handler binds something static, the result of [f]
   is dropped ([rewrite_code_body]). It does not go into the bodies of code.

   The README.md of middle_end/flambda2/rocq/ explains the terms
   equivalent and refines. The proofs are in
   FlambdaRecHandlersStatedProofs.v, which needs no review. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaKind FlambdaTermLanguage
  FlambdaSemanticsSpec FlambdaNormaliseSpec FlambdaStatedScopeSpec.
Import ListNotations.

(* Applies [f], given what is known there, to the handler of every
   recursive continuation. [S] is what is known of the variables bound
   around the term. *)
Fixpoint rewrite_rec_handlers_stated (f : stated_in_scope -> expr -> expr)
    (S : stated_in_scope) (e : expr) {struct e} : expr :=
  match e with
  | Let x kind d body =>
    Let x kind d
      (rewrite_rec_handlers_stated f ((x, stated_of_named S d) :: S) body)
  | Let_set_of_closures xs decls slots body =>
    Let_set_of_closures xs decls slots
      (rewrite_rec_handlers_stated f (params_stated xs [] S) body)
  | Let_static bindings body =>
    Let_static bindings (rewrite_rec_handlers_stated f S body)
  | Let_cont_non_recursive k h body =>
    Let_cont_non_recursive k (rewrite_rec_handlers_stated_in_handler f S h)
      (rewrite_rec_handlers_stated f S body)
  | Let_cont_recursive handlers body =>
    Let_cont_recursive
      (map (fun '(k, h) => (k, rewrite_rec_handler_stated f S h)) handlers)
      (rewrite_rec_handlers_stated f S body)
  | Apply _ | Apply_cont _ | Switch _ _ | Invalid => e
  end
with rewrite_rec_handlers_stated_in_handler
    (f : stated_in_scope -> expr -> expr) (S : stated_in_scope)
    (h : continuation_handler) {struct h} : continuation_handler :=
  match h with
  | Handler params metadata handler =>
    Handler params metadata
      (rewrite_rec_handlers_stated f
         (params_stated params (hm_params_subkinds metadata) S) handler)
  end
with rewrite_rec_handler_stated (f : stated_in_scope -> expr -> expr)
    (S : stated_in_scope) (h : continuation_handler) {struct h}
    : continuation_handler :=
  match h with
  | Handler params metadata handler =>
    Handler params metadata
      (rewrite_code_body
         (f (params_stated params (hm_params_subkinds metadata) S))
         (rewrite_rec_handlers_stated f
            (params_stated params (hm_params_subkinds metadata) S) handler))
  end.

(* If, for every [S] and [e], [f S e] is equivalent to [e] in every state
   where [S] holds of the variables ([stated_hold]), then so is
   [rewrite_rec_handlers_stated f S e]. *)
Definition rewrite_rec_handlers_stated_equivalent_statement : Prop :=
  ∀ f : stated_in_scope -> expr -> expr,
    (∀ (S : stated_in_scope) (e : expr) (vars : env) (conts : cont_env)
       (statics : static_env) (hp : heap) (rd : read_record),
       stated_hold statics S vars ->
       equivalent (State e vars conts statics hp rd)
         (State (f S e) vars conts statics hp rd)) ->
    ∀ (S : stated_in_scope) (e : expr) (vars : env) (conts : cont_env)
      (statics : static_env) (hp : heap) (rd : read_record),
      stated_hold statics S vars ->
      equivalent (State e vars conts statics hp rd)
        (State (rewrite_rec_handlers_stated f S e) vars conts statics hp rd).

(* The same with refinement in place of equivalence, for the rewrites
   of the term before. *)
Definition rewrite_rec_handlers_stated_refines_statement : Prop :=
  ∀ f : stated_in_scope -> expr -> expr,
    (∀ (S : stated_in_scope) (e : expr) (vars : env) (conts : cont_env)
       (statics : static_env) (hp : heap) (rd : read_record),
       stated_hold statics S vars ->
       refines (State e vars conts statics hp rd)
         (State (f S e) vars conts statics hp rd)) ->
    ∀ (S : stated_in_scope) (e : expr) (vars : env) (conts : cont_env)
      (statics : static_env) (hp : heap) (rd : read_record),
      stated_hold statics S vars ->
      refines (State e vars conts statics hp rd)
        (State (rewrite_rec_handlers_stated f S e) vars conts statics hp rd).
