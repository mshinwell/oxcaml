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

(* Inlining a continuation at the end of its scope, as an equivalence.

   This file is to be reviewed: [tail_args_stated],
   [inline_tail_conts_kinded] and the statement.

   FlambdaNormaliseSpec.inline_tail_conts can replace a tail application of
   a non-recursive continuation with its handler, binding the parameters to
   the arguments by [Let]s. [inline_cont_at_tail] looks through [Let] and
   [Let_static] and requires as many arguments as parameters. The result
   refines the term, but normalising the term after Simplify needs an
   equivalence.

   FlambdaSemanticsApplyContSpec.apply_cont_value checks the kinds of the
   arguments
   and what the handler states about their nullability and subkind. A [Let]
   tests only a kind (decision D25, at parameters). FlambdaInlineSpec.let_params
   uses [Value] for a missing kind. The model keeps a separate list of
   kinds; the compiler gives every parameter a kind.

   [inline_tail_conts_kinded] also requires one kind per parameter, and
   checks [tail_args_stated] with nothing known of the variables bound
   before the [Let_cont]. Where it does not inline the continuation, it
   keeps the binding with its rewritten handler and body. The statement says
   that the pass is an equivalence under all environments; the README.md of
   middle_end/flambda2/rocq/ explains these terms. It commutes with renaming
   ([inline_tail_conts_kinded_equivariant_statement],
   FlambdaValidatorEquivarianceSpec.v).

   The proofs are in FlambdaInlineTailProofs.v, which needs no review. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaKind FlambdaTermLanguage
  FlambdaSemanticsSpec FlambdaNormaliseSpec FlambdaStatedScopeSpec.
Import ListNotations.

(* [tail_args_stated] looks through [Let] and [Let_static] for [Apply_cont].
   Each [Let] adds what is known of its variable to [S]. At the application,
   [are_stated] checks each argument paired with an entry of [sks]. *)
Fixpoint tail_args_stated (S : stated_in_scope) (sks : list param_subkind)
    (body : expr) : bool :=
  match body with
  | Let x _ d body => tail_args_stated ((x, stated_of_named S d) :: S) sks body
  | Let_static _ body => tail_args_stated S sks body
  | Apply_cont ac => are_stated S (ac_args ac) sks
  | Let_set_of_closures _ _ _ _ | Let_cont_non_recursive _ _ _
  | Let_cont_recursive _ _ | Apply _ | Switch _ _ | Invalid =>
    false
  end.

Fixpoint inline_tail_conts_kinded (e : expr) : expr :=
  match e with
  | Let x kind d body => Let x kind d (inline_tail_conts_kinded body)
  | Let_set_of_closures xs decls slots body =>
    Let_set_of_closures xs decls slots (inline_tail_conts_kinded body)
  | Let_static bindings body =>
    Let_static bindings (inline_tail_conts_kinded body)
  | Let_cont_non_recursive k (Handler params metadata handler) body =>
    let handler' := inline_tail_conts_kinded handler in
    let body' := inline_tail_conts_kinded body in
    let kept :=
      Let_cont_non_recursive k (Handler params metadata handler') body'
    in
    if Nat.eqb (length params) (length (hm_params_kinds metadata))
       && tail_args_stated [] (hm_params_subkinds metadata) body'
    then
      match inline_cont_at_tail k params metadata handler' body' with
      | Some inlined => inlined
      | None => kept
      end
    else kept
  | Let_cont_recursive handlers body =>
    Let_cont_recursive handlers (inline_tail_conts_kinded body)
  | Apply _ | Apply_cont _ | Switch _ _ | Invalid => e
  end.

Definition inline_tail_conts_kinded_equivalent_statement : Prop :=
  ∀ e : expr, expr_equivalent e (inline_tail_conts_kinded e).
