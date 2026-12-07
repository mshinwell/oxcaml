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

(* Moving a continuation binding into the handler that alone uses it.

   This file is to be reviewed: [sink_let_conts] and
   [sink_into_handler], which are extracted and run by the validation of
   middle_end/flambda2/tests/semantics/, and the statement.

   Simplify can inline a non-recursive continuation at its single
   inlinable use (simplify/simplify_let_cont_expr.ml,
   [is_single_inlinable_use] and
   [Upwards_env.add_linearly_used_inlinable_continuation];
   simplify/simplify_apply_cont_expr.ml,
   [inline_linearly_used_continuation]). [inline_tail_conts]
   (FlambdaNormaliseSpec.v) inlines it only where the application ends
   the body of the [Let_cont]. The front end also leaves such an
   application in the handler of a continuation bound further on, as in
   the body of a [while] loop and at the end of every compilation unit:

     let_cont k1 (x) = h1 in
     let y = d in
     let_cont k2 (z) = cont k1 (z) in
     body

   where [body] applies [k2] and not [k1]. If the move avoids capture,
   [sink_let_conts] puts the binding of [k1] inside the handler of [k2].
   It leaves inlining to [inline_tail_conts]. The statement says that the
   move preserves behaviour under all environments.

   The README.md of middle_end/flambda2/rocq/ explains the validation and
   behaviour. The proofs are in FlambdaSinkContsProofs.v. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaSemanticsSpec
  FlambdaNormaliseSpec FlambdaUnusedContsSpec.
Import ListNotations.

(* Does [inline_cont_at_tail] accept this body for inlining [k] with
   handler [h]? *)
Definition applied_at_tail (k : continuation) (h : continuation_handler)
    (body : expr) : bool :=
  match h with
  | Handler params metadata handler =>
    match inline_cont_at_tail k params metadata handler body with
    | Some _ => true
    | None => false
    end
  end.

(* No parameter of the list is free in the handler. *)
Definition params_not_free (params : list variable)
    (h : continuation_handler) : bool :=
  forallb (fun param => negb (var_free_in_handler_b param h)) params.

(* Move the binding of [k] into a handler that passes [applied_at_tail],
   or return [None]. The free-name checks prevent capture and keep each
   use, including a use in a trap action, within scope. *)
Fixpoint sink_into_handler (k : continuation) (h : continuation_handler)
    (body : expr) : option expr :=
  match body with
  | Let x kind d body =>
    if var_free_in_handler_b x h then None
    else option_map (Let x kind d) (sink_into_handler k h body)
  | Let_set_of_closures _ _ _ _ => None
  | Let_static bindings body =>
    option_map (Let_static bindings) (sink_into_handler k h body)
  | Let_cont_non_recursive k' (Handler params' metadata' handler') body =>
    if negb (cont_free_b k body)
       && negb (cont_free_in_handler_b k h)
       && params_not_free params' h
    then
      match sink_into_handler k h handler' with
      | Some sunk =>
        Some (Let_cont_non_recursive k' (Handler params' metadata' sunk) body)
      | None =>
        if applied_at_tail k h handler'
        then
          Some
            (Let_cont_non_recursive k'
               (Handler params' metadata'
                  (Let_cont_non_recursive k h handler'))
               body)
        else None
      end
    else if
      negb (Pos.eqb k k')
      && negb (cont_free_b k handler')
      && negb (cont_free_in_handler_b k' h)
    then
      option_map
        (Let_cont_non_recursive k' (Handler params' metadata' handler'))
        (sink_into_handler k h body)
    else None
  | Let_cont_recursive _ _ | Apply _ | Apply_cont _ | Switch _ _ | Invalid =>
    None
  end.

(* At each non-recursive [Let_cont] it visits, [sink_let_conts] rewrites
   the handler and the body before trying to move the binding. *)
Fixpoint sink_let_conts (e : expr) : expr :=
  match e with
  | Let x kind d body => Let x kind d (sink_let_conts body)
  | Let_set_of_closures xs decls slots body =>
    Let_set_of_closures xs decls slots (sink_let_conts body)
  | Let_static bindings body => Let_static bindings (sink_let_conts body)
  | Let_cont_non_recursive k (Handler params metadata handler) body =>
    let h := Handler params metadata (sink_let_conts handler) in
    let body := sink_let_conts body in
    match sink_into_handler k h body with
    | Some sunk => sunk
    | None => Let_cont_non_recursive k h body
    end
  | Let_cont_recursive handlers body =>
    Let_cont_recursive handlers (sink_let_conts body)
  | Apply _ | Apply_cont _ | Switch _ _ | Invalid => e
  end.

Definition sink_let_conts_equivalent_statement : Prop :=
  ∀ e : expr, expr_equivalent e (sink_let_conts e).
