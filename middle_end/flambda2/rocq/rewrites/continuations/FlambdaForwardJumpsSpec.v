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

(* Forwarding jumps through continuations of no parameters, an equivalence.

   This file is to be reviewed: [forward_jumps] and what it is made of,
   and the statement. FlambdaForwardJumpsProofs.v needs no review. The
   README.md of middle_end/flambda2/rocq/ explains the terms normalisation,
   equivalent, and the term before and the term after.

   [forward_jumps] gives an entry ([jump_entry]) to a non-recursive
   continuation [k] with no parameters and no parameter kinds, where
   [forwarding] accepts it: the handler of [k] is one [Apply_cont], [k] is
   not an exception handler, that [Apply_cont] does not name [k], and no
   continuation or variable that it names is bound in the body of the
   [Let_cont]. An [Apply_cont] of a continuation with an entry, to no
   arguments, becomes the [Apply_cont] of the handler if neither has a trap
   action ([forward_apply_cont]), and so does an arm of a [Switch]; Simplify
   and [forward_arm] can instead copy the trap action of the handler into a
   goto arm. The [Let_cont] stays, for
   FlambdaUnusedContsSpec.remove_unused_conts to remove once unused.

   FlambdaForwardSpec.forward_applications only refines, so it is for the
   term before. Simplify can remove a parameter whose argument is always the
   same constant and bind it by a [Let] at the head of the handler
   (simplify/simplify_let_cont_expr.ml, [add_lets_around_handler]).
   If the whole handler becomes a [Switch] on a naked immediate constant
   with a matching arm, FlambdaNormaliseSpec.fold_constants replaces it
   with that arm's [Apply_cont]. Forwarding calls to that handler in the
   term after requires an equivalence. The
   validation applies FlambdaForwardKindedSpec.forward_kinded there, which
   forwards applications with arguments too; this pass is extracted as well.

   The pass commutes with renaming ([forward_jumps_equivariant_statement],
   validation/names/FlambdaValidatorEquivarianceSpec.v). *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaSemanticsSpec
  FlambdaNormaliseSpec FlambdaForwardSpec.
Import ListNotations.

(* The entry of [k] among the continuations in scope: that of [forwarding]
   if [k] has no parameters and its handler gives no kinds, else [None].
   [handler] is the handler after the pass, and [body] is the scope of [k]. *)
Definition jump_entry (k : continuation) (params : list variable)
    (metadata : handler_metadata) (handler body : expr)
    : option (list variable * apply_cont) :=
  match params, hm_params_kinds metadata with
  | [], [] => forwarding k [] metadata handler body
  | _, _ => None
  end.

Fixpoint forward_jumps_under (F : forwards) (e : expr) : expr :=
  match e with
  | Let x kind d body => Let x kind d (forward_jumps_under F body)
  | Let_set_of_closures xs decls slots body =>
    Let_set_of_closures xs decls slots (forward_jumps_under F body)
  | Let_static bindings body =>
    Let_static bindings (forward_jumps_under F body)
  | Let_cont_non_recursive k (Handler params metadata handler) body =>
    let handler := forward_jumps_under F handler in
    Let_cont_non_recursive k (Handler params metadata handler)
      (forward_jumps_under
         ((k, jump_entry k params metadata handler body) :: F) body)
  | Let_cont_recursive handlers body =>
    let F := map (fun '(k, _) => (k, None)) handlers ++ F in
    Let_cont_recursive
      (map (fun '(k, h) => (k, forward_jumps_in_handler F h)) handlers)
      (forward_jumps_under F body)
  | Apply _ | Invalid => e
  | Apply_cont ac => Apply_cont (forward_apply_cont F ac)
  | Switch scrutinee arms =>
    Switch scrutinee
      (map (fun arm => (fst arm, forward_apply_cont F (snd arm))) arms)
  end
with forward_jumps_in_handler (F : forwards) (h : continuation_handler)
    : continuation_handler :=
  match h with
  | Handler params metadata handler =>
    Handler params metadata (forward_jumps_under F handler)
  end.

Definition forward_jumps (e : expr) : expr := forward_jumps_under [] e.

Definition forward_jumps_equivalent_statement : Prop :=
  ∀ e : expr, expr_equivalent e (forward_jumps e).
