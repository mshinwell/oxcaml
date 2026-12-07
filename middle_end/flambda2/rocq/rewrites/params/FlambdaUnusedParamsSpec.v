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

(* Removing the parameters of a continuation that its handler does not use.

   This file is to be reviewed: [drop_unused_params] and what it is made
   of, which are extracted and run by the validation of
   middle_end/flambda2/tests/semantics/, and the statement.

   Simplify removes such a parameter and its argument at every application
   (simplify/simplify_let_cont_expr.ml, [decide_param_usage_non_recursive],
   which keeps the [exn_bucket]; [Apply_cont_rewrite.create] and
   [make_rewrite] in simplify/apply_cont_rewrite.ml).

   [drop_unused_params] removes a parameter that [var_free_b] does not find
   free in the handler: in the rewritten handler at a non-recursive
   [Let_cont], in the handler as it stands at a recursive one. Each
   [Apply_cont], including one in a [Switch] arm, loses the arguments of
   the parameters removed from its own continuation ([masks]). The pass
   keeps the first exception parameter and all parameters of an [Apply]'s
   return and exception continuations ([returned_to]). Simplify can add a
   wrapper (simplify/expr_builder.ml, [New_wrapper]) or drop extra exception
   arguments. A recursive handler keeps a parameter it only passes on;
   Simplify's [decide_param_usage_recursive] may remove it. It does not go
   into the bodies of code: [rewrite_code] (FlambdaNormaliseSpec.v) does.

   The result refines the term under all environments
   ([drop_unused_params_refines_statement]) but need not be equivalent to
   it, as a removed argument is no longer evaluated: a term that is
   undefined because a variable there has no value may become defined. So
   the pass is for the term before. [drop_unused_params_equivariant_statement]
   (validation/names/FlambdaValidatorEquivarianceSpec.v) says that the pass
   commutes with renaming. README.md of middle_end/flambda2/rocq/ explains
   these terms. The proofs are in FlambdaUnusedParamsProofs.v. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaContainerTypesSpec
  FlambdaSemanticsSpec FlambdaNormaliseSpec.
Import ListNotations.

(* ======================================================================== *)
(* Which parameters are kept                                                *)
(* ======================================================================== *)

(* The elements of [l] at the positions where [mask] is [true], up to the
   end of the shorter of the two. *)
Fixpoint keep {A : Type} (mask : list bool) (l : list A) : list A :=
  match mask, l with
  | true :: mask, a :: l => a :: keep mask l
  | false :: mask, _ :: l => keep mask l
  | _, _ => []
  end.

(* [keep], where [None] keeps every element. *)
Definition keep_all_or {A : Type} (mask : option (list bool)) (l : list A)
    : list A :=
  match mask with
  | Some mask => keep mask l
  | None => l
  end.

(* For the continuations in scope, the most recently bound first, which
   parameters are kept. A continuation that is not listed keeps them
   all. *)
Definition masks : Type := list (continuation * option (list bool)).

Definition mask_of (known : masks) (k : continuation) : option (list bool) :=
  match lookup k known with
  | Some mask => mask
  | None => None
  end.

(* An application with the arguments of removed parameters removed. Its
   trap action stays. *)
Definition drop_args (known : masks) (ac : apply_cont) : apply_cont :=
  Apply_cont_expr (ac_continuation ac)
    (keep_all_or (mask_of known (ac_continuation ac)) (ac_args ac))
    (ac_trap_action ac).

(* Whether some [Apply] of [e] may have [k] as its return or exception
   continuation. It does not look at bindings of [k] in between, so it
   may answer [true] where the answer is [false], never the reverse. *)
Fixpoint returned_to (k : continuation) (e : expr) : bool :=
  match e with
  | Let _ _ _ body | Let_set_of_closures _ _ _ body | Let_static _ body =>
    returned_to k body
  | Let_cont_non_recursive _ h body =>
    returned_to_in_handler k h || returned_to k body
  | Let_cont_recursive handlers body =>
    existsb (fun '(_, h) => returned_to_in_handler k h) handlers
    || returned_to k body
  | Apply ap =>
    Pos.eqb k (ap_continuation ap) || Pos.eqb k (ap_exn_continuation ap)
  | Apply_cont _ | Switch _ _ | Invalid => false
  end
with returned_to_in_handler (k : continuation) (h : continuation_handler)
    : bool :=
  match h with
  | Handler _ _ handler => returned_to k handler
  end.

(* Which parameters a handler uses, if not all. A parameter is used if
   [var_free_b] says that it may be free, and the first parameter of an
   exception handler, the exception, counts as used. *)
Definition used_params (is_exn_handler : bool) (params : list variable)
    (handler : expr) : option (list bool) :=
  let mask := map (fun param => var_free_b param handler) params in
  let mask :=
    match is_exn_handler, mask with
    | true, _ :: mask => true :: mask
    | _, _ => mask
    end
  in
  if forallb (fun used => used) mask then None else Some mask.

(* The metadata of a handler with the kinds and subkinds of the removed
   parameters removed. An exception handler stays one. *)
Definition keep_kinds (mask : option (list bool))
    (metadata : handler_metadata) : handler_metadata :=
  match mask with
  | Some mask =>
    {| hm_params_kinds := keep mask (hm_params_kinds metadata);
       hm_params_subkinds := keep mask (hm_params_subkinds metadata);
       hm_is_exn_handler := hm_is_exn_handler metadata |}
  | None => metadata
  end.

(* Which parameters the handler of a recursive continuation uses, if not
   all, as it stands. If an [Apply] in [whole], the [Let_cont] of the
   continuation, returns to the continuation, all are kept. *)
Definition used_params_in_loop (k : continuation) (h : continuation_handler)
    (whole : expr) : option (list bool) :=
  match h with
  | Handler params metadata handler =>
    if returned_to k whole then None
    else used_params (hm_is_exn_handler metadata) params handler
  end.

(* ======================================================================== *)
(* The pass                                                                 *)
(* ======================================================================== *)

Fixpoint drop_params (known : masks) (e : expr) : expr :=
  match e with
  | Let x kind d body => Let x kind d (drop_params known body)
  | Let_set_of_closures xs decls slots body =>
    Let_set_of_closures xs decls slots (drop_params known body)
  | Let_static bindings body => Let_static bindings (drop_params known body)
  | Let_cont_non_recursive k (Handler params metadata handler) body =>
    let handler := drop_params known handler in
    let mask :=
      if returned_to k body then None
      else used_params (hm_is_exn_handler metadata) params handler
    in
    Let_cont_non_recursive k
      (Handler (keep_all_or mask params) (keep_kinds mask metadata) handler)
      (drop_params ((k, mask) :: known) body)
  | Let_cont_recursive handlers body =>
    let known :=
      map (fun '(k, h) => (k, used_params_in_loop k h e)) handlers ++ known
    in
    Let_cont_recursive
      (map
         (fun '(k, h) =>
            (k, drop_params_in_loop known (used_params_in_loop k h e) h))
         handlers)
      (drop_params known body)
  | Apply _ | Invalid => e
  | Apply_cont ac => Apply_cont (drop_args known ac)
  | Switch scrutinee arms =>
    Switch scrutinee
      (map (fun arm => (fst arm, drop_args known (snd arm))) arms)
  end
with drop_params_in_loop (known : masks) (mask : option (list bool))
    (h : continuation_handler) : continuation_handler :=
  match h with
  | Handler params metadata handler =>
    Handler (keep_all_or mask params) (keep_kinds mask metadata)
      (drop_params known handler)
  end.

Definition drop_unused_params (e : expr) : expr := drop_params [] e.

Definition drop_unused_params_refines_statement : Prop :=
  ∀ e : expr, expr_refines e (drop_unused_params e).
