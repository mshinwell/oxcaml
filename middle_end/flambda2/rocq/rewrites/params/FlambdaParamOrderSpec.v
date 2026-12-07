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

(* The parameters of a continuation in the order its handler first names them.

   This file is to be reviewed: [order_params] and what it is made of,
   and the statement.

   Simplify puts each parameter that it adds to a continuation in front of
   those it added before (simplify/continuation_extra_params_and_args.ml,
   [add]); the rewrites of the validation that add one put it where their
   own rule says. [order_params], a normalisation, orders the parameters of
   handlers, and the arguments of the applications of their continuations,
   by one rule.

   At a non-recursive [Let_cont] of [k] ([order_node]), the parameters of the
   handler go in the order in which they first occur in the list of its free
   variables (FlambdaBindersSpec.free_variables_of_expr), which follows the
   text, every arm of a [Switch] included; those not in the list come last,
   in the order they have in the term ([use_order]). Their kinds and subkinds
   go with them, and so do the arguments of the applications of [k] in the
   body outside the bodies of code ([order_args]). The node is left as it is
   if the handler is an exception handler, if its parameters are not distinct
   or not as many as their kinds, or if a mention of [k] in the body outside
   code is not an application to as many arguments ([all_apply_with]).

   [order_params] makes this rewrite at each non-recursive [Let_cont] that
   FlambdaSpineWalkSpec.walk_spine reaches, its handler and body first. The
   walk does not go into the handlers of recursive continuations, whose
   parameters keep their order, nor into the bodies of code.

   The statement says that the result is equivalent to the term, under all
   environments, for the machine of FlambdaSemanticsSpec.v, which does not
   execute trap actions. The README.md of middle_end/flambda2/rocq/ explains
   the terms normalisation, equivalent and under all environments. The proofs
   are in FlambdaParamOrderProofs.v, which needs no review. *)

From Stdlib Require Import ZArith List Bool Arith.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaKind FlambdaTermLanguage
  FlambdaContainerTypesSpec FlambdaSemanticsSpec FlambdaBindersSpec
  FlambdaSpineWalkSpec
  FlambdaForwardArmSpec.
Import ListNotations.

(* ======================================================================== *)
(* The order                                                                *)
(* ======================================================================== *)

(* The key of a parameter: its position in [free], the list of the free
   variables of the handler, or the length of [free] if it is not there. *)
Definition param_use_key (free : list variable) (x : variable) : nat :=
  match position_of x free with
  | Some i => i
  | None => length free
  end.

(* Inserts an entry (key, position) in a list sorted by key, after the
   entries with the same key. *)
Fixpoint insert_by_use (entry : nat * nat) (l : list (nat * nat))
    : list (nat * nat) :=
  match l with
  | [] => [entry]
  | e :: rest =>
    if Nat.leb (fst e) (fst entry) then e :: insert_by_use entry rest
    else entry :: l
  end.

(* Inserts the entries of [params], numbered from [i], one by one in
   [sorted]. *)
Fixpoint use_entries (free : list variable) (i : nat)
    (params : list variable) (sorted : list (nat * nat))
    : list (nat * nat) :=
  match params with
  | [] => sorted
  | x :: params =>
    use_entries free (S i) params
      (insert_by_use (param_use_key free x, i) sorted)
  end.

(* The positions of the parameters, in the order in which the handler
   first names them. *)
Definition use_order (params : list variable) (handler : expr) : list nat :=
  map snd (use_entries (free_variables_of_expr handler) 0 params []).

(* The elements of [l] at the positions in [order], or [None] if [l] has no
   element at one of them. *)
Fixpoint in_order {A : Type} (order : list nat) (l : list A)
    : option (list A) :=
  match order with
  | [] => Some []
  | i :: order =>
    match nth_error l i, in_order order l with
    | Some a, Some rest => Some (a :: rest)
    | _, _ => None
    end
  end.

(* Whether [order] has [n] entries, each below [n], and holds every position
   below [n]. [use_order] always passes this test; the proof of the
   equivalence uses only the test to know that the order is a permutation of
   the positions. *)
Definition is_order (n : nat) (order : list nat) : bool :=
  Nat.eqb (length order) n
  && forallb (fun j => Nat.ltb j n) order
  && forallb (fun i => existsb (Nat.eqb i) order) (seq 0 n).

(* ======================================================================== *)
(* The applications of the continuation                                     *)
(* ======================================================================== *)

(* The trap action of the [Apply_cont], if any, does not name [k], and if
   the [Apply_cont] applies [k], it has [n] arguments. *)
Definition apply_cont_with (k : continuation) (n : nat) (ac : apply_cont)
    : bool :=
  match ac_trap_action ac with
  | Some action => negb (Pos.eqb (trap_action_handler action) k)
  | None => true
  end
  && (if Pos.eqb (ac_continuation ac) k
      then Nat.eqb (length (ac_args ac)) n
      else true).

(* Every mention of [k] in the term is an [Apply_cont] that passes
   [apply_cont_with]: no call returns or raises to [k], and no [Let_cont]
   inside binds [k] again. The bodies of code are not looked into. *)
Fixpoint all_apply_with (k : continuation) (n : nat) (e : expr) {struct e}
    : bool :=
  match e with
  | Let _ _ _ body | Let_set_of_closures _ _ _ body => all_apply_with k n body
  | Let_static _ body => all_apply_with k n body
  | Let_cont_non_recursive k' h body =>
    negb (Pos.eqb k' k)
    && handler_all_apply_with k n h
    && all_apply_with k n body
  | Let_cont_recursive handlers body =>
    forallb
      (fun '(k', h) => negb (Pos.eqb k' k) && handler_all_apply_with k n h)
      handlers
    && all_apply_with k n body
  | Apply ap =>
    negb (Pos.eqb (ap_continuation ap) k)
    && negb (Pos.eqb (ap_exn_continuation ap) k)
  | Apply_cont ac => apply_cont_with k n ac
  | Switch _ arms => forallb (fun '(_, ac) => apply_cont_with k n ac) arms
  | Invalid => true
  end
with handler_all_apply_with (k : continuation) (n : nat)
    (h : continuation_handler) {struct h} : bool :=
  match h with
  | Handler _ _ handler => all_apply_with k n handler
  end.

(* Puts the arguments of an application of [k] in [order], if [order] names
   only positions that they have; any other [Apply_cont] is left as it is. *)
Definition order_args_of (k : continuation) (order : list nat)
    (ac : apply_cont) : apply_cont :=
  if Pos.eqb (ac_continuation ac) k
  then
    match in_order order (ac_args ac) with
    | Some args =>
      {| ac_continuation := ac_continuation ac;
         ac_args := args;
         ac_trap_action := ac_trap_action ac |}
    | None => ac
    end
  else ac.

(* [order_args_of] at every application of [k] in the term, including in the
   handlers of the continuations bound in it, but not in the bodies of code. *)
Fixpoint order_args (k : continuation) (order : list nat) (e : expr)
    {struct e} : expr :=
  match e with
  | Let x kind d body => Let x kind d (order_args k order body)
  | Let_set_of_closures xs decls slots body =>
    Let_set_of_closures xs decls slots (order_args k order body)
  | Let_static bindings body =>
    Let_static bindings (order_args k order body)
  | Let_cont_non_recursive k' h body =>
    Let_cont_non_recursive k' (order_args_in_handler k order h)
      (order_args k order body)
  | Let_cont_recursive handlers body =>
    Let_cont_recursive
      (map (fun '(k', h) => (k', order_args_in_handler k order h)) handlers)
      (order_args k order body)
  | Apply_cont ac => Apply_cont (order_args_of k order ac)
  | Switch scrutinee arms =>
    Switch scrutinee
      (map (fun '(n, ac) => (n, order_args_of k order ac)) arms)
  | Apply _ | Invalid => e
  end
with order_args_in_handler (k : continuation) (order : list nat)
    (h : continuation_handler) {struct h} : continuation_handler :=
  match h with
  | Handler params metadata handler =>
    Handler params metadata (order_args k order handler)
  end.

(* ======================================================================== *)
(* The pass                                                                 *)
(* ======================================================================== *)

(* The subkinds of [n] parameters: the first [n] entries of [sks], then
   [any_value], which states nothing, for each entry that [sks] lacks. *)
Fixpoint subkinds_of (n : nat) (sks : list param_subkind)
    : list param_subkind :=
  match n with
  | O => []
  | S n =>
    match sks with
    | [] => any_value :: subkinds_of n []
    | ps :: sks => ps :: subkinds_of n sks
    end
  end.

(* The subkinds of [n] parameters, in [order]. If every entry of [sks] is
   [any_value], the result is the empty list. *)
Definition subkinds_in_order (order : list nat) (n : nat)
    (sks : list param_subkind) : list param_subkind :=
  if subkinds_say_nothing sks then []
  else
    match in_order order (subkinds_of n sks) with
    | Some sks' => sks'
    | None => []
    end.

(* The rewrite of one node: at a non-recursive [Let_cont], the parameters
   of the handler, their kinds and subkinds, and the arguments of the
   applications of its continuation, in the order of [use_order]. *)
Definition order_node (e : expr) : expr :=
  match e with
  | Let_cont_non_recursive k (Handler params metadata handler) body =>
    let n := length params in
    let order := use_order params handler in
    if negb (hm_is_exn_handler metadata)
       && distinct params
       && Nat.eqb (length (hm_params_kinds metadata)) n
       && is_order n order
       && all_apply_with k n body
    then
      match
        in_order order params, in_order order (hm_params_kinds metadata)
      with
      | Some params', Some kinds' =>
        Let_cont_non_recursive k
          (Handler params'
             {| hm_params_kinds := kinds';
                hm_params_subkinds :=
                  subkinds_in_order order n (hm_params_subkinds metadata);
                hm_is_exn_handler := false |}
             handler)
          (order_args k order body)
      | _, _ => e
      end
    else e
  | Let _ _ _ _ | Let_set_of_closures _ _ _ _ | Let_static _ _
  | Let_cont_recursive _ _ | Apply _ | Apply_cont _ | Switch _ _ | Invalid => e
  end.

(* The pass: [order_node] at each non-recursive [Let_cont] that
   [walk_spine] reaches, its handler and body first. *)
(* CR-someday mshinwell: [order_params] can leave a handler out of the
   order of [use_order]. Ordering the arguments of an application of an
   outer continuation can change which parameter the handler names
   first. *)
Definition order_params (e : expr) : expr := walk_spine order_node e.

(* The result is equivalent to the term, under all environments. *)
Definition order_params_equivalent_statement : Prop :=
  ∀ e : expr, expr_equivalent e (order_params e).
