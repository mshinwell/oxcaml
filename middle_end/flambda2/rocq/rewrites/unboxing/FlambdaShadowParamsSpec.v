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


(* A normalisation that binds parameters of continuations to themselves.

   [shadow_expr sites] puts at the head of each handler a [Let] binding to
   itself, with the kind that the handler gives it, each parameter at a
   position that [sites] gives for the continuation: k (p) = body becomes
   k (p) = let p = p in body. Where the parameters of a handler are not
   distinct it puts no [Let] at its head, but still rewrites its body. It
   leaves the bodies of code to FlambdaNormaliseSpec.rewrite_code.
   [shadow_params] is the pass at the positions [shadow_positions].

   Where Simplify unboxes a parameter that holds a tagged immediate
   (simplify/unboxing/), the continuation gets one more parameter, for
   the number. In the validation only
   FlambdaRenameApartSpec.rename_apart_avoiding makes names, and the [Let]
   gives it a binder to name. FlambdaTwinParamsSpec.twin_params can then
   make that new name the parameter and the old one a second parameter,
   its twin. A round of the second phase of the validation applies this
   pass (FlambdaValidateSpec.with_twins) when the rewrites before it in
   the round leave the term before unchanged up to bound names.

   [shadow_expr_equivalent_statement]: the result is equivalent to the
   term under all environments, whatever the positions. The README.md of
   middle_end/flambda2/rocq/ explains the terms normalisation, equivalent,
   under all environments and the term before.

   This file is to be reviewed: [shadow_expr] and what it is made of,
   which the validation of middle_end/flambda2/tests/semantics/ extracts
   and runs, and the statement. The validation runs [shadow_positions]
   too, and nothing is assumed of it: the statement holds at any
   positions. The statements that the pass commutes with renaming and
   keeps scope are in FlambdaValidatorEquivarianceSpec.v and
   FlambdaStaticsScopeSpec.v. The proofs are in
   FlambdaShadowParamsProofs.v, which needs no review. *)

From Stdlib Require Import ZArith List Bool Arith.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaKind FlambdaTermLanguage
  FlambdaContainerTypesSpec FlambdaPrimitive FlambdaSemanticsSpec
  FlambdaNormaliseSpec FlambdaUntagParamsSpec.
Import ListNotations.

(* ======================================================================== *)
(* The rewrite                                                              *)
(* ======================================================================== *)

(* [e] under a [Let] binding each parameter at a position of [us] to
   itself, with its kind; [i] is the position of the first parameter. *)
Fixpoint shadow_lets (us : list nat) (i : nat) (params : list variable)
    (kinds : list flambda_kind) (e : expr) : expr :=
  match params, kinds with
  | p :: params, kind :: kinds =>
    if at_position us i
    then Let p kind (Simple (Var p)) (shadow_lets us (S i) params kinds e)
    else shadow_lets us (S i) params kinds e
  | _, _ => e
  end.

Fixpoint shadow_expr (sites : positions) (e : expr) {struct e} : expr :=
  match e with
  | Let x kind d body => Let x kind d (shadow_expr sites body)
  | Let_set_of_closures xs decls slots body =>
    Let_set_of_closures xs decls slots (shadow_expr sites body)
  | Let_static bindings body => Let_static bindings (shadow_expr sites body)
  | Let_cont_non_recursive k h body =>
    Let_cont_non_recursive k
      (shadow_handler sites (positions_of sites k) h)
      (shadow_expr sites body)
  | Let_cont_recursive handlers body =>
    Let_cont_recursive
      (map
         (fun '(k, h) => (k, shadow_handler sites (positions_of sites k) h))
         handlers)
      (shadow_expr sites body)
  | Apply _ | Apply_cont _ | Switch _ _ | Invalid => e
  end
with shadow_handler (sites : positions) (us : list nat)
    (h : continuation_handler) {struct h} : continuation_handler :=
  match h with
  | Handler params metadata handler =>
    Handler params metadata
      (if distinct params
       then
         shadow_lets us 0 params (hm_params_kinds metadata)
           (shadow_expr sites handler)
       else shadow_expr sites handler)
  end.

(* The result is equivalent to the term under all environments,
   whatever the positions. *)
Definition shadow_expr_equivalent_statement : Prop :=
  ∀ (sites : positions) (e : expr),
    expr_equivalent e (shadow_expr sites e).

(* ======================================================================== *)
(* The positions that the pass is run with                                  *)
(* ======================================================================== *)

(* The handlers that a term binds outside code, each with its name. *)
Fixpoint handlers_of (e : expr) {struct e}
    : list (continuation * continuation_handler) :=
  match e with
  | Let _ _ _ body | Let_set_of_closures _ _ _ body | Let_static _ body =>
    handlers_of body
  | Let_cont_non_recursive k h body =>
    (k, h) :: handlers_in_handler h ++ handlers_of body
  | Let_cont_recursive handlers body =>
    flat_map (fun '(k, h) => (k, h) :: handlers_in_handler h) handlers
    ++ handlers_of body
  | Apply _ | Apply_cont _ | Switch _ _ | Invalid => []
  end
with handlers_in_handler (h : continuation_handler) {struct h}
    : list (continuation * continuation_handler) :=
  match h with
  | Handler _ _ handler => handlers_of handler
  end.

(* Whether the expression untags the variable somewhere outside code. *)
Fixpoint untagged_in (p : variable) (e : expr) {struct e} : bool :=
  match e with
  | Let _ _ d body =>
    match untag_of d with
    | Some q => Pos.eqb q p
    | None => false
    end
    || untagged_in p body
  | Let_set_of_closures _ _ _ body | Let_static _ body => untagged_in p body
  | Let_cont_non_recursive _ h body =>
    untagged_in_handler p h || untagged_in p body
  | Let_cont_recursive handlers body =>
    existsb (fun '(_, h) => untagged_in_handler p h) handlers
    || untagged_in p body
  | Apply _ | Apply_cont _ | Switch _ _ | Invalid => false
  end
with untagged_in_handler (p : variable) (h : continuation_handler)
    {struct h} : bool :=
  match h with
  | Handler _ _ handler => untagged_in p handler
  end.

(* Whether the application passes the variable at a position that
   [needed] gives for its continuation. *)
Definition gives_needed (needed : positions) (p : variable)
    (ac : apply_cont) : bool :=
  var_in_simples p
    (moved_from (positions_of needed (ac_continuation ac)) 0 (ac_args ac)).

(* Whether some application in the expression, outside code, passes the
   variable at such a position ([gives_needed]). *)
Fixpoint given_needed (needed : positions) (p : variable) (e : expr)
    {struct e} : bool :=
  match e with
  | Let _ _ _ body | Let_set_of_closures _ _ _ body | Let_static _ body =>
    given_needed needed p body
  | Let_cont_non_recursive _ h body =>
    given_needed_in_handler needed p h || given_needed needed p body
  | Let_cont_recursive handlers body =>
    existsb (fun '(_, h) => given_needed_in_handler needed p h) handlers
    || given_needed needed p body
  | Apply _ | Invalid => false
  | Apply_cont ac => gives_needed needed p ac
  | Switch _ arms => existsb (fun '(_, ac) => gives_needed needed p ac) arms
  end
with given_needed_in_handler (needed : positions) (p : variable)
    (h : continuation_handler) {struct h} : bool :=
  match h with
  | Handler _ _ handler => given_needed needed p handler
  end.

(* The positions of the parameters of kind [Value] that the handler
   untags or passes at a position of [needed]; [i] is the position of
   the first parameter. *)
Fixpoint needed_from (needed : positions) (i : nat) (params : list variable)
    (kinds : list flambda_kind) (handler : expr) : list nat :=
  match params, kinds with
  | p :: params, kind :: kinds =>
    if kind_eqb kind Value
       && (untagged_in p handler || given_needed needed p handler)
    then i :: needed_from needed (S i) params kinds handler
    else needed_from needed (S i) params kinds handler
  | _, _ => []
  end.

Definition needed_of (needed : positions) (h : continuation_handler)
    : list nat :=
  match h with
  | Handler params metadata handler =>
    if hm_is_exn_handler metadata then []
    else needed_from needed 0 params (hm_params_kinds metadata) handler
  end.

(* One round: the positions of each handler, given those of the round
   before. *)
Definition needed_round (hs : list (continuation * continuation_handler))
    (needed : positions) : positions :=
  map (fun '(k, h) => (k, needed_of needed h)) hs.

Fixpoint needed_positions (rounds : nat)
    (hs : list (continuation * continuation_handler)) (needed : positions)
    : positions :=
  match rounds with
  | O => needed
  | S rounds => needed_positions rounds hs (needed_round hs needed)
  end.

(* The positions of the parameters of kind [Value] of handlers outside code
   that are not exception handlers, found by six rounds from none; names
   are compared with no regard for scope ([needed_round]). *)
Definition shadow_positions (e : expr) : positions :=
  needed_positions 6 (handlers_of e) [].

(* The pass at the positions that it finds, or the term itself where it
   finds none. *)
Definition shadow_params (e : expr) : expr :=
  match count_positions (shadow_positions e) with
  | O => e
  | S _ => shadow_expr (shadow_positions e) e
  end.
