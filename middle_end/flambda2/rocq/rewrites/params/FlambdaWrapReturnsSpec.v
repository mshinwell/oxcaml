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

(* The removal of an unused parameter of a continuation that a call returns to.

   This file is to be reviewed: [wrap_returns] and what it is made of,
   which are extracted and run by the validation of
   middle_end/flambda2/tests/semantics/, and the statement. The
   validation applies the pass to the term before Simplify.

   Simplify removes a parameter that the handler of a continuation does
   not use (simplify/simplify_let_cont_expr.ml,
   [decide_param_usage_non_recursive]), and makes a call that returns to
   the continuation return instead to a wrapper: a continuation bound at
   the call that applies the old one to the results that are left
   (simplify/expr_builder.ml, [rewrite_fixed_arity_apply] and
   [rewrite_fixed_arity_continuation0], the case [New_wrapper]). The pass
   does the same where FlambdaUnusedParamsSpec.drop_unused_params and
   FlambdaDeadParamsSpec.drop_dead_params stop, at a continuation that a
   call returns to (FlambdaUnusedParamsSpec.returned_to).

   The wrapper is bound to the name of the continuation, and its parameters
   have the names of the handler's, so the pass makes no name. As the
   handler of a non-recursive [Let_cont] is not in the scope of its name,
   the wrapper applies the continuation bound outside. A later round can
   rename it apart (FlambdaRenameApartSpec.rename_apart_avoiding).

   The pass commutes with renaming ([wrap_returns_equivariant_statement],
   FlambdaValidatorEquivarianceSpec.v) and keeps scope
   ([wrap_returns_keeps_scope_statement], FlambdaStaticsScopeSpec.v). The
   proofs are in FlambdaWrapReturnsProofs.v, and the README.md of
   middle_end/flambda2/rocq/ explains the terms used here. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaKind FlambdaTermLanguage
  FlambdaContainerTypesSpec FlambdaSemanticsSpec FlambdaNormaliseSpec
  FlambdaUnaliasParamsSpec.
Import ListNotations.

(* No trap action of an [Apply_cont] names [k]. An application of [k]
   may carry a trap action that names another continuation. *)
Definition trap_free_of (k : continuation) (ac : apply_cont) : bool :=
  match ac_trap_action ac with
  | Some action => negb (Pos.eqb (trap_action_handler action) k)
  | None => true
  end.

(* Every mention of [k] in a term is an application of [k] or the
   return continuation of a call, and [k] is not bound again. The bodies of
   code are not looked into: code runs with its own continuations. *)
Fixpoint only_applied_or_returned_to (k : continuation) (e : expr)
    {struct e} : bool :=
  match e with
  | Let _ _ _ body | Let_set_of_closures _ _ _ body =>
    only_applied_or_returned_to k body
  | Let_static _ body => only_applied_or_returned_to k body
  | Let_cont_non_recursive k' h body =>
    negb (Pos.eqb k' k)
    && handler_only_applied_or_returned_to k h
    && only_applied_or_returned_to k body
  | Let_cont_recursive handlers body =>
    forallb
      (fun '(k', h) =>
         negb (Pos.eqb k' k) && handler_only_applied_or_returned_to k h)
      handlers
    && only_applied_or_returned_to k body
  | Apply ap => negb (Pos.eqb (ap_exn_continuation ap) k)
  | Apply_cont ac => trap_free_of k ac
  | Switch _ arms => forallb (fun '(_, ac) => trap_free_of k ac) arms
  | Invalid => true
  end
with handler_only_applied_or_returned_to (k : continuation)
    (h : continuation_handler) {struct h} : bool :=
  match h with
  | Handler _ _ handler => only_applied_or_returned_to k handler
  end.

Definition one_if_same (k k' : continuation) : nat :=
  if Pos.eqb k' k then 1 else 0.

(* How many times a term applies [k] or has a call that returns to [k]. *)
Fixpoint uses_of (k : continuation) (e : expr) {struct e} : nat :=
  match e with
  | Let _ _ _ body | Let_set_of_closures _ _ _ body => uses_of k body
  | Let_static _ body => uses_of k body
  | Let_cont_non_recursive _ h body =>
    uses_in_handler k h + uses_of k body
  | Let_cont_recursive handlers body =>
    list_sum (map (fun '(_, h) => uses_in_handler k h) handlers)
    + uses_of k body
  | Apply ap => one_if_same k (ap_continuation ap)
  | Apply_cont ac => one_if_same k (ac_continuation ac)
  | Switch _ arms =>
    list_sum (map (fun '(_, ac) => one_if_same k (ac_continuation ac)) arms)
  | Invalid => 0
  end
with uses_in_handler (k : continuation) (h : continuation_handler)
    {struct h} : nat :=
  match h with
  | Handler _ _ handler => uses_of k handler
  end.

(* The handler of the wrapper, for [k] without its parameter at position
   [i]: it has the parameters and the kinds of the old handler of [k], and
   applies [k] to its parameters but that one. *)
Definition wrapper (k : continuation) (i : nat) (params : list variable)
    (metadata : handler_metadata) : continuation_handler :=
  Handler params metadata
    (Apply_cont
       {| ac_continuation := k;
          ac_args := map Var (drop_nth i params);
          ac_trap_action := None |}).

(* The term with the argument at position [i] removed from every
   application of [k], and every call that returns to [k] put under a
   [Let_cont] that binds [k] to the handler [w]. *)
Fixpoint wrap_uses (k : continuation) (i : nat) (w : continuation_handler)
    (e : expr) {struct e} : expr :=
  match e with
  | Let x kind d body => Let x kind d (wrap_uses k i w body)
  | Let_set_of_closures xs decls slots body =>
    Let_set_of_closures xs decls slots (wrap_uses k i w body)
  | Let_static bindings body => Let_static bindings (wrap_uses k i w body)
  | Let_cont_non_recursive k' h body =>
    Let_cont_non_recursive k' (wrap_uses_in_handler k i w h)
      (wrap_uses k i w body)
  | Let_cont_recursive handlers body =>
    Let_cont_recursive
      (map (fun '(k', h) => (k', wrap_uses_in_handler k i w h)) handlers)
      (wrap_uses k i w body)
  | Apply ap =>
    if Pos.eqb (ap_continuation ap) k
    then Let_cont_non_recursive k w (Apply ap)
    else e
  | Apply_cont ac => Apply_cont (drop_arg_of k i ac)
  | Switch scrutinee arms =>
    Switch scrutinee (map (fun '(n, ac) => (n, drop_arg_of k i ac)) arms)
  | Invalid => e
  end
with wrap_uses_in_handler (k : continuation) (i : nat)
    (w : continuation_handler) (h : continuation_handler) {struct h}
    : continuation_handler :=
  match h with
  | Handler params metadata handler =>
    Handler params metadata (wrap_uses k i w handler)
  end.

(* The handler [h] of [k] and the body of its [Let_cont] without the
   parameter at position [i], which [h] does not use. A [k] that is used
   once is left as it is: where that use is a call, Simplify inlines the
   handler into its wrapper and gets back the term, up to names. *)
Definition wrap_return (i : nat) (k : continuation)
    (h : continuation_handler) (body : expr)
    : option (continuation_handler * expr) :=
  match h with
  | Handler params metadata handler =>
    match nth_error params i with
    | Some p =>
      if negb (hm_is_exn_handler metadata)
         && distinct params
         && negb (var_free_b p handler)
         && only_applied_or_returned_to k body
         && (2 <=? uses_of k body)
      then
        Some
          (Handler (drop_nth i params)
             {| hm_params_kinds := drop_nth i (hm_params_kinds metadata);
                hm_params_subkinds :=
                  drop_nth i (hm_params_subkinds metadata);
                hm_is_exn_handler := false |}
             handler,
           wrap_uses k i (wrapper k i params metadata) body)
      else None
    | None => None
    end
  end.

(* [wrap_return] at the highest position below [i] at which it applies.
   The search stops at the first removal. Where that removal makes a
   wrapper, the wrapper binds [k] again, so [wrap_return] would refuse the
   new body. *)
Fixpoint wrap_from (i : nat) (k : continuation) (h : continuation_handler)
    (body : expr) : continuation_handler * expr :=
  match i with
  | O => (h, body)
  | S i =>
    match wrap_return i k h body with
    | Some (h', body') => (h', body')
    | None => wrap_from i k h body
    end
  end.

(* The pass tries every non-recursive [Let_cont] after its handler and its
   body. It does not search recursive handlers or the bodies of code for a
   [Let_cont] to rewrite; the validation uses [rewrite_rec_handlers] and
   FlambdaNormaliseSpec.rewrite_code there. *)
Fixpoint wrap_returns (e : expr) {struct e} : expr :=
  match e with
  | Let x kind d body => Let x kind d (wrap_returns body)
  | Let_set_of_closures xs decls slots body =>
    Let_set_of_closures xs decls slots (wrap_returns body)
  | Let_static bindings body => Let_static bindings (wrap_returns body)
  | Let_cont_non_recursive k (Handler params metadata handler) body =>
    let h := Handler params metadata (wrap_returns handler) in
    let body := wrap_returns body in
    let '(h, body) := wrap_from (length params) k h body in
    Let_cont_non_recursive k h body
  | Let_cont_recursive handlers body =>
    Let_cont_recursive handlers (wrap_returns body)
  | Apply _ | Apply_cont _ | Switch _ _ | Invalid => e
  end.

(* The result refines the term, under all environments. It is not an
   equivalence: the machine tests the kind of the arguments where a handler
   is applied, and an [Apply_cont] that loses an argument loses its test. *)
Definition wrap_returns_refines_statement : Prop :=
  ∀ e : expr, expr_refines e (wrap_returns e).
