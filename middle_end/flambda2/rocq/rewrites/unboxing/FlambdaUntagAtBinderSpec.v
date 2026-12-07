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

(* A normalisation that binds an untagging at the head of a handler.

   When Simplify unboxes a tagged immediate returned by a call, a wrapper
   untags the result ([unbox_arg], simplify/unboxing/unboxing_epa.ml).
   The term before Simplify may untag it only later.

   A parameter states what [hm_params_subkinds] says of it: whether it may
   be null, and its subkind. The rewrite selects non-recursive handlers
   with distinct parameters to which a call in the [Let_cont] body returns,
   excluding exception handlers. For each parameter [x] that states at least
   "not null, a tagged immediate", [untagging_at_head] tries to bind its
   untagging at entry using the variable of its first untagging. In the
   simplest case the pass turns
     k (x) = H[ let u = Untag_immediate (x) in body ]
   into
     k (x) = let u = Untag_immediate (x) in H[ body ]
   Under another binder of [u] in [H], the first untagging stays in place.

   The statements are of the machine that has no step where a handler is
   entered with values that its parameters' subkinds do not accept
   ([apply_cont_value]; decision D25, at parameters). Without that test the
   equivalence is false: where the call returns a block and a second call,
   before the untagging, does not end, the term diverges but the result has
   no step at the head of the handler.

   This file is to be reviewed: [bind_untaggings] and what it is made of,
   and the two statements. The proofs are in FlambdaUntagAtBinderProofs.v,
   which needs no review, and FlambdaUntagAtBinderNamesSpec.v states that
   the pass commutes with renaming and keeps scope. The README.md of
   middle_end/flambda2/rocq/ explains the term equivalent. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaKind FlambdaTermLanguage
  FlambdaContainerTypesSpec FlambdaValueSpec FlambdaPrimitive
  FlambdaPrimitiveSpec FlambdaSemanticsSpec FlambdaNormaliseSpec
  FlambdaUntagParamsSpec FlambdaSubkindSpec FlambdaSubkindOrderSpec.
Import ListNotations.

(* ======================================================================== *)
(* The parameters that state a tagged immediate                             *)
(* ======================================================================== *)

(* What a parameter states is at least "not null, a tagged immediate": it
   may not be null, and its subkind is a tagged immediate or a variant with
   no constructor that is a block ([param_says_at_least]). *)
Definition states_tagged (ps : param_subkind) : bool :=
  param_says_at_least ps (false, Subkind_tagged_immediate).

(* The parameters of a handler that state it, in their order. A parameter
   states the entry at its position, and nothing beyond the end of the
   list. *)
Fixpoint tagged_params (params : list variable) (sks : list param_subkind)
    : list variable :=
  match params, sks with
  | p :: params, ps :: sks =>
    if states_tagged ps then p :: tagged_params params sks
    else tagged_params params sks
  | _, _ => []
  end.

(* ======================================================================== *)
(* The untaggings of a parameter in its handler                             *)
(* ======================================================================== *)

(* Whether a [Let] at [kind] of [d] untags [x] to a naked immediate. A
   [Let] of that untagging at another kind has no step. *)
Definition untags (x : variable) (kind : flambda_kind) (d : named) : bool :=
  kind_eqb kind untagged_kind
  && match untag_of d with
     | Some p => Pos.eqb p x
     | None => false
     end.

(* The variables that the [Let]s of [e] bind to the untagging of [x],
   outside code and not under a binder of [x], in the order of one walk: a
   [Let] before its body, a handler before the body of its [Let_cont]. *)
Fixpoint untaggings (x : variable) (e : expr) {struct e} : list variable :=
  match e with
  | Let y kind d body =>
    (if untags x kind d then [y] else [])
    ++ (if Pos.eqb y x then [] else untaggings x body)
  | Let_set_of_closures ys _ _ body =>
    if among x ys then [] else untaggings x body
  | Let_static _ body => untaggings x body
  | Let_cont_non_recursive _ h body =>
    untaggings_in_handler x h ++ untaggings x body
  | Let_cont_recursive handlers body =>
    flat_map (fun '(_, h) => untaggings_in_handler x h) handlers
    ++ untaggings x body
  | Apply _ | Apply_cont _ | Switch _ _ | Invalid => []
  end
with untaggings_in_handler (x : variable) (h : continuation_handler)
    {struct h} : list variable :=
  match h with
  | Handler params _ handler =>
    if among x params then [] else untaggings x handler
  end.

(* The first of them. It is a [match] rather than a function of Rocq's
   library, so that its extraction adds no function from that library. *)
Definition first_untagging (x : variable) (e : expr) : option variable :=
  match untaggings x e with
  | [] => None
  | u :: _ => Some u
  end.

(* Outside code, remove each [Let] binding [u] to the untagging of [x].
   At any other binding of [x] or [u], leave its scope unchanged. *)
Fixpoint drop_untagging (x u : variable) (e : expr) {struct e} : expr :=
  match e with
  | Let y kind d body =>
    if Pos.eqb y u
    then if untags x kind d then drop_untagging x u body else e
    else if Pos.eqb y x then e
    else Let y kind d (drop_untagging x u body)
  | Let_set_of_closures ys decls slots body =>
    if among x ys || among u ys then e
    else Let_set_of_closures ys decls slots (drop_untagging x u body)
  | Let_static bindings body => Let_static bindings (drop_untagging x u body)
  | Let_cont_non_recursive k h body =>
    Let_cont_non_recursive k (drop_untagging_in_handler x u h)
      (drop_untagging x u body)
  | Let_cont_recursive handlers body =>
    Let_cont_recursive
      (map (fun '(k, h) => (k, drop_untagging_in_handler x u h)) handlers)
      (drop_untagging x u body)
  | Apply _ | Apply_cont _ | Switch _ _ | Invalid => e
  end
with drop_untagging_in_handler (x u : variable) (h : continuation_handler)
    {struct h} : continuation_handler :=
  match h with
  | Handler params metadata handler =>
    if among x params || among u params then h
    else Handler params metadata (drop_untagging x u handler)
  end.

(* ======================================================================== *)
(* The rewrite                                                              *)
(* ======================================================================== *)

(* The body [handler] with the untagging of [x] bound at its head, to the
   variable [u] of the first untagging of [x]. Nothing changes where there
   is none, where [u] is a parameter, or where [u] is free in [handler]. *)
Definition untagging_at_head (params : list variable) (x : variable)
    (handler : expr) : expr :=
  match first_untagging x handler with
  | Some u =>
    if negb (among u params) && negb (var_free_b u handler)
    then
      Let u untagged_kind (Prim (Unary Untag_immediate) [Var x])
        (drop_untagging x u handler)
    else handler
  | None => handler
  end.

(* Whether a call in [e], outside code, returns to [k]. A [Let_cont] that
   binds [k] hides it in its body, and a recursive one in its handlers
   too. *)
Fixpoint returns_to (k : continuation) (e : expr) {struct e} : bool :=
  match e with
  | Let _ _ _ body | Let_set_of_closures _ _ _ body | Let_static _ body =>
    returns_to k body
  | Let_cont_non_recursive k' h body =>
    returns_to_in_handler k h
    || (negb (Pos.eqb k' k) && returns_to k body)
  | Let_cont_recursive handlers body =>
    negb (among k (map fst handlers))
    && (existsb (fun '(_, h) => returns_to_in_handler k h) handlers
        || returns_to k body)
  | Apply ap => Pos.eqb (ap_continuation ap) k
  | Apply_cont _ | Switch _ _ | Invalid => false
  end
with returns_to_in_handler (k : continuation) (h : continuation_handler)
    {struct h} : bool :=
  match h with
  | Handler _ _ handler => returns_to k handler
  end.

(* For a non-recursive, non-exception handler with distinct parameters to
   which a call returns, apply [untagging_at_head] to the parameters
   selected by [tagged_params], from last to first. *)
(* CR-someday mshinwell: [bind_untaggings] does not make Simplify's shape
   where a call returns to a continuation that is applied elsewhere too: a
   parameter for the number, and a wrapper at each call. *)
Fixpoint bind_untaggings (e : expr) {struct e} : expr :=
  match e with
  | Let x kind d body => Let x kind d (bind_untaggings body)
  | Let_set_of_closures xs decls slots body =>
    Let_set_of_closures xs decls slots (bind_untaggings body)
  | Let_static bindings body => Let_static bindings (bind_untaggings body)
  | Let_cont_non_recursive k h body =>
    Let_cont_non_recursive k
      (bind_untaggings_in_handler (returns_to k body) h)
      (bind_untaggings body)
  | Let_cont_recursive handlers body =>
    Let_cont_recursive handlers (bind_untaggings body)
  | Apply _ | Apply_cont _ | Switch _ _ | Invalid => e
  end
with bind_untaggings_in_handler (returned_to : bool)
    (h : continuation_handler) {struct h} : continuation_handler :=
  match h with
  | Handler params metadata handler =>
    Handler params metadata
      (if returned_to && negb (hm_is_exn_handler metadata) && distinct params
       then
         fold_right (untagging_at_head params) (bind_untaggings handler)
           (tagged_params params (hm_params_subkinds metadata))
       else bind_untaggings handler)
  end.

(* ======================================================================== *)
(* The statements                                                           *)
(* ======================================================================== *)

(* Where a binder states at least "not null, a tagged immediate",
   untagging a value that the test of the binder accepts gives a naked
   immediate. *)
Definition untagging_of_stated_statement : Prop :=
  ∀ (statics : static_env) (ps : param_subkind) (v : value),
    states_tagged ps = true ->
    value_at statics ps v = true ->
    ∃ i : Z,
      eval_unary_primitive statics Untag_immediate v
      = Some (Value_const (Naked_immediate i)).

(* The result is equivalent to the term, under all environments. It rests
   on the test that [apply_cont_value] makes where a handler is entered
   (decision D25, at parameters); the head comment says why. *)
Definition bind_untaggings_equivalent_statement : Prop :=
  ∀ e : expr, expr_equivalent e (bind_untaggings e).
