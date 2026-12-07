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

(* A continuation with the same handler as an outer one applies the outer one.
   This normalisation is an equivalence; middle_end/flambda2/rocq/README.md
   explains both terms.

   This file is to be reviewed: [share_handlers] and what it is made of,
   which are extracted and run by the validation of
   middle_end/flambda2/tests/semantics/, and the statement.

   The pass follows Simplify (simplify/simplify_let_cont_expr.ml,
   [rebuild_single_non_recursive_handler]). Simplify compares the handler
   of a non-recursive continuation that it does not inline, that is not an
   exception handler and that is neither one [Apply_cont] nor [Invalid],
   with those kept in scope ([Upwards_env.find_unique_continuation_handler]).
   If one matches, the continuation becomes a [Shortcut_to] the other, and
   [apply] (simplify/continuation_shortcut.ml) redirects its applications;
   if none does, [Upwards_env.add_non_inlinable_continuation] keeps it.

   [share_handlers] uses [share_with] to look for matches with a [sharable]
   outer handler. On a match, the inner handler applies the outer
   continuation to its own parameters. [forward_applications] and
   [shortcut_switches] can then redirect the applications of the inner
   continuation, and [remove_unused_conts] removes its binding once it is
   unused. The pass pairs parameters in order; Simplify can permute them
   ([Matching_for_unique_handler] in simplify/rebuilt_expr.ml). The search
   for a match with a given outer handler stops at handlers and recursive
   bindings. It excludes every [Let] that [may_be_static] recognises, even
   in code, where Simplify can compare an immutable block or array, or a
   boxed number, whose [Let] remains. It does share with an outer
   continuation that Simplify marks cold, or inlines where the validation
   keeps it. The statements that the pass commutes with renaming and keeps
   scope are in FlambdaValidatorEquivarianceSpec.v and
   FlambdaLoopsScopeSpec.v. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaContainerTypesSpec
  FlambdaSemanticsSpec FlambdaCompareSpec FlambdaNormaliseSpec
  FlambdaUnusedContsSpec.
Import ListNotations.

(* What Simplify may bind to a symbol: a set of closures, an immutable block
   or array, a boxed number. Simplify does not compare a set of closures and
   binds the others to symbols at the toplevel; [straight] refuses them all. *)
Definition may_be_static (d : named) : bool :=
  match d with
  | Set_of_closures _ _ | Closure_of_set _ _ _ => true
  | Prim (Variadic _) _ | Prim (Unary (Box_number _)) _ => true
  | Simple _ | Prim _ _ | Project_value_slot _ _
  | Project_value_slot_from _ _ _ | Project_function_slot _ _ _ =>
    false
  end.

(* At most [lets] [Let]s, none of what may be static, that end in an
   [Apply_cont] with no trap action. *)
Fixpoint straight (lets : nat) (e : expr) {struct e} : bool :=
  match e with
  | Let _ _ d body =>
    if may_be_static d
    then false
    else
      match lets with
      | O => false
      | S lets => straight lets body
      end
  | Apply_cont ac => no_trap_action ac
  | Let_set_of_closures _ _ _ _ | Let_static _ _
  | Let_cont_non_recursive _ _ _ | Let_cont_recursive _ _ | Apply _
  | Switch _ _ | Invalid =>
    false
  end.

(* A handler that Simplify compares with those in scope: not an exception
   handler, with 1 to 31 [Let]s that [straight] accepts; 31 is one less than
   [max_hash_depth] (simplify/rebuilt_expr.ml). *)
Definition sharable (h : continuation_handler) : bool :=
  match h with
  | Handler _ metadata (Let _ _ _ _ as handler) =>
    negb (hm_is_exn_handler metadata) && straight 31 handler
  | Handler _ _ _ => false
  end.

Definition handler_params (h : continuation_handler) : list variable :=
  match h with
  | Handler params _ _ => params
  end.

(* [h'] is the same as [h] up to bound names, with the parameters in the
   same order; its parameters are distinct, and no variable of [xs] and no
   continuation of [ks] is free in it. *)
Definition same_handler (h : continuation_handler) (xs : list variable)
    (ks : list continuation) (h' : continuation_handler) : bool :=
  handler_eqb [] [] h' h
  && distinct (handler_params h')
  && negb (existsb (fun x => var_free_in_handler_b x h') xs)
  && negb (existsb (fun c => cont_free_in_handler_b c h') ks).

(* Under the binding of [k] to [h], a handler that passes [same_handler]
   applies [k]; [xs] and [ks] are the names bound since, [k] in [ks]. It does
   not go into handlers, recursive [Let_cont]s, code or a rebinding of [k]. *)
Fixpoint share_with (k : continuation) (h : continuation_handler)
    (xs : list variable) (ks : list continuation) (e : expr) : expr :=
  match e with
  | Let x kind d body => Let x kind d (share_with k h (x :: xs) ks body)
  | Let_set_of_closures ys decls slots body =>
    Let_set_of_closures ys decls slots (share_with k h (ys ++ xs) ks body)
  | Let_static bindings body => Let_static bindings (share_with k h xs ks body)
  | Let_cont_non_recursive k' (Handler params metadata handler) body =>
    if Pos.eqb k' k
    then e
    else
      Let_cont_non_recursive k'
        (if same_handler h xs ks (Handler params metadata handler)
         then
           Handler params metadata
             (Apply_cont (Apply_cont_expr k (map Var params) None))
         else Handler params metadata handler)
        (share_with k h xs (k' :: ks) body)
  | Let_cont_recursive _ _ | Apply _ | Apply_cont _ | Switch _ _ | Invalid =>
    e
  end.

(* [share_with] at each non-recursive continuation whose handler is
   [sharable], the inner ones first. It does not go into the handlers of
   recursive continuations, static bindings or code. *)
Fixpoint share_handlers (e : expr) : expr :=
  match e with
  | Let x kind d body => Let x kind d (share_handlers body)
  | Let_set_of_closures xs decls slots body =>
    Let_set_of_closures xs decls slots (share_handlers body)
  | Let_static bindings body => Let_static bindings (share_handlers body)
  | Let_cont_non_recursive k (Handler params metadata handler) body =>
    let h := Handler params metadata (share_handlers handler) in
    let body := share_handlers body in
    Let_cont_non_recursive k h
      (if sharable h then share_with k h [] [k] body else body)
  | Let_cont_recursive handlers body =>
    Let_cont_recursive handlers (share_handlers body)
  | Apply _ | Apply_cont _ | Switch _ _ | Invalid => e
  end.

Definition share_handlers_equivalent_statement : Prop :=
  ∀ e : expr, expr_equivalent e (share_handlers e).
