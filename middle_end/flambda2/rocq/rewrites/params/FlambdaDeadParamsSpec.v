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

(* Removing dead parameters, including those only passed round a loop.

   This file is to be reviewed: [drop_dead_params] and what it is made
   of, which are extracted and run by the validation of
   middle_end/flambda2/tests/semantics/, and the statement.

   The front end makes each mutable variable that a loop assigns a
   parameter of its recursive continuation. Where the variable is read
   only to compute its next value ([steps := !steps + 2]), Simplify removes
   the parameter: [required_names] (simplify/flow/data_flow_graph.ml) does
   not include it, and [decide_param_usage_recursive]
   (simplify/simplify_let_cont_expr.ml) then removes it.

   [drop_dead_params] is FlambdaUnusedParamsSpec.drop_unused_params with
   two additions. Going up the term, it removes each unused [Let] whose
   defining expression may go (FlambdaNormaliseSpec.named_may_go), so a
   [Let] used only by a removed argument goes too. At a recursive
   [Let_cont], [settle] searches for a mask for each handler, a choice of
   the parameters to keep ([masks]). No parameter that a mask removes is
   free in its handler rewritten under the masks found. The search starts
   by removing every parameter; if it does not end within two more rounds
   than there are parameters, the loop keeps every parameter.

   The result refines the term under all environments
   ([drop_dead_params_refines_statement]). The pass is a normalisation of
   the term before: removing an argument or a [Let] can make an undefined term
   defined. The search accepts masks only when one more round leaves them
   as they are ([masks_eqb]). The pass commutes with renaming
   ([drop_dead_params_equivariant]).

   The README.md of middle_end/flambda2/rocq/ explains normalisation,
   refinement and the term before. The proofs, in FlambdaDeadParamsProofs.v,
   need no review. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaContainerTypesSpec
  FlambdaSemanticsSpec FlambdaNormaliseSpec FlambdaUnusedParamsSpec.
Import ListNotations.

(* ======================================================================== *)
(* The search for the masks of a loop                                       *)
(* ======================================================================== *)

Fixpoint bools_eqb (l l' : list bool) : bool :=
  match l, l' with
  | [], [] => true
  | b :: l, b' :: l' => Bool.eqb b b' && bools_eqb l l'
  | _, _ => false
  end.

Definition mask_eqb (mask mask' : option (list bool)) : bool :=
  match mask, mask' with
  | None, None => true
  | Some mask, Some mask' => bools_eqb mask mask'
  | _, _ => false
  end.

(* The same names with the same masks, in the same order. *)
Fixpoint masks_eqb (known known' : masks) : bool :=
  match known, known' with
  | [], [] => true
  | (k, mask) :: known, (k', mask') :: known' =>
    Pos.eqb k k' && mask_eqb mask mask' && masks_eqb known known'
  | _, _ => false
  end.

(* The first of [loop], [next loop], [next (next loop)] and so on that
   [next] leaves as it is, if it is among the first [fuel]; else [None]. *)
Fixpoint settle (fuel : nat) (next : masks -> masks) (loop : masks)
    : option masks :=
  match fuel with
  | O => None
  | S fuel =>
    let loop' := next loop in
    if masks_eqb loop' loop then Some loop else settle fuel next loop'
  end.

(* How many parameters the handlers have, all together. *)
Definition count_params
    (handlers : list (continuation * continuation_handler)) : nat :=
  fold_right (fun '(_, Handler params _ _) n => length params + n) 0 handlers.

(* ======================================================================== *)
(* The pass                                                                 *)
(* ======================================================================== *)

(* [drop_dead known e] removes from [e] the unused [Let]s that may go, the
   arguments of the parameters that [known] removes, and, at each
   continuation that [e] binds and no [Apply] returns to ([returned_to]),
   the parameters that [used_params] drops, with their arguments. It does
   not go into the bodies of code. [live_params inside kept h] is the mask
   of the handler [h] of a loop rewritten under [inside]: [None] if [kept],
   and otherwise [used_params] of the rewritten handler.
   [drop_dead_in_loop inside kept h] is [h] rewritten, with that mask. *)
Fixpoint drop_dead (known : masks) (e : expr) : expr :=
  match e with
  | Let x kind d body =>
    let body := drop_dead known body in
    if var_free_b x body || negb (named_may_go d) then Let x kind d body
    else body
  | Let_set_of_closures xs decls slots body =>
    Let_set_of_closures xs decls slots
      (drop_dead known body)
  | Let_static bindings body => Let_static bindings (drop_dead known body)
  | Let_cont_non_recursive k (Handler params metadata handler) body =>
    let handler := drop_dead known handler in
    let mask :=
      if returned_to k body then None
      else used_params (hm_is_exn_handler metadata) params handler
    in
    Let_cont_non_recursive k
      (Handler (keep_all_or mask params) (keep_kinds mask metadata) handler)
      (drop_dead ((k, mask) :: known) body)
  | Let_cont_recursive handlers body =>
    (* The masks of the handlers rewritten under [loop]. *)
    let next (loop : masks) : masks :=
      map (fun '(k, h) => (k, live_params (loop ++ known) (returned_to k e) h))
        handlers
    in
    let settled :=
      settle (S (S (count_params handlers))) next
        (map (fun '(k, _) => (k, Some [])) handlers)
    in
    (* Whether the handler of [k] keeps all its parameters. *)
    let kept (k : continuation) : bool :=
      match settled with
      | Some _ => returned_to k e
      | None => true
      end
    in
    let loop :=
      match settled with
      | Some loop => loop
      | None => map (fun '(k, _) => (k, None)) handlers
      end
    in
    Let_cont_recursive
      (map (fun '(k, h) => (k, drop_dead_in_loop (loop ++ known) (kept k) h))
         handlers)
      (drop_dead (loop ++ known) body)
  | Apply _ | Invalid => e
  | Apply_cont ac => Apply_cont (drop_args known ac)
  | Switch scrutinee arms =>
    Switch scrutinee
      (map (fun arm => (fst arm, drop_args known (snd arm))) arms)
  end
with live_params (inside : masks) (kept : bool) (h : continuation_handler)
    : option (list bool) :=
  match h with
  | Handler params metadata handler =>
    if kept then None
    else
      used_params (hm_is_exn_handler metadata) params
        (drop_dead inside handler)
  end
with drop_dead_in_loop (inside : masks) (kept : bool)
    (h : continuation_handler) : continuation_handler :=
  match h with
  | Handler params metadata handler =>
    let handler := drop_dead inside handler in
    let mask :=
      if kept then None
      else used_params (hm_is_exn_handler metadata) params handler
    in
    Handler (keep_all_or mask params) (keep_kinds mask metadata) handler
  end.

Definition drop_dead_params (e : expr) : expr := drop_dead [] e.

Definition drop_dead_params_refines_statement : Prop :=
  ∀ e : expr, expr_refines e (drop_dead_params e).
