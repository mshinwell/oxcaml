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

(* Loopify turns self tail calls into jumps to a recursive continuation.
   The README.md of middle_end/flambda2/rocq/ explains the common terms.

   This file is to be reviewed: [loopify_unit] and what it is made of,
   which are extracted and run by the validation of
   middle_end/flambda2/tests/semantics/, and the statement.

   The front end marks functions for loopify
   (from_lambda/closure_conversion.ml, [Default_loopify_and_tailrec] and
   [Always_loopify]; terms/loopify_attribute.ml, [should_loopify]). In
   [simplify_function_body], simplify/simplify_set_of_closures.ml makes the
   continuation [self] and simplify/simplify_expr.ml simplifies

     let_cont rec self (params) = body in cont self (params)

   In simplify/simplify_apply_expr.ml, [simplify_direct_function_call]
   tells full applications apart. In [simplify_direct_full_application],
   [loopify_decision_for_call] checks that the callee is the closure of the
   function ([my_closure]) up to aliases, that the call returns to the
   function's return continuation or never returns, and that its exception
   continuation is the function's own, with no extra arguments.
   [simplify_self_tail_call] then makes the jump.

   The model has no depth variables ([my_depth], [next_depth]). For every
   list of code ids, each with a name for its loop continuation, the rewrite
   refines the term before Simplify under all environments
   ([loopify_unit_refines_statement]). FlambdaLoopifyProofs.v needs no
   review. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaCode
  FlambdaContainerTypesSpec
  FlambdaSemanticsSpec FlambdaNormaliseSpec FlambdaUnusedContsSpec.
Import ListNotations.

(* ======================================================================== *)
(* The body of the loop                                                     *)
(* ======================================================================== *)

(* CR mshinwell: a self tail call passes the region for its result
   ([Apply.return_mode]) and has a position; Simplify's
   [loopify_decision_for_call] compares neither with the function's, and
   the model has no regions, so this rewrite says nothing about them. A
   trial from source found no call that passes the three tests with a
   return mode other than the function's own region parameters: the type
   checker refuses a local-returning call in tail position outside an
   exclave, and the conversion from Lambda gives a call the function's
   return continuation only where no region that the function opened is
   still open. The position can differ ([@nontail] inside an exclave),
   which looks harmless. Discrepancy V4-1. *)

(* A full call of the closure the code was called with, returning where
   the code returns. [params_arity] is the arity of the parameters of
   the code. *)
Definition is_self_tail_call (my_closure : variable) (params_arity : arity)
    (ret exn : continuation) (ap : apply_expr) : bool :=
  match ap_callee ap with
  | Some (Var x) => Pos.eqb x my_closure
  | Some (Symbol _ | Const _) | None => false
  end
  && Nat.eqb (length (ap_args_arity ap)) (length params_arity)
  && Pos.eqb (ap_continuation ap) ret
  && Pos.eqb (ap_exn_continuation ap) exn
  && no_exn_extra_args ap.

(* The expression with each self tail call replaced by an application of
   [self] to the arguments of the call. *)
Fixpoint loop_calls (my_closure : variable) (params_arity : arity)
    (ret exn self : continuation) (e : expr) : expr :=
  match e with
  | Let x kind d body =>
    Let x kind d (loop_calls my_closure params_arity ret exn self body)
  | Let_set_of_closures xs decls slots body =>
    Let_set_of_closures xs decls slots
      (loop_calls my_closure params_arity ret exn self body)
  | Let_static bindings body =>
    Let_static bindings (loop_calls my_closure params_arity ret exn self body)
  | Let_cont_non_recursive k h body =>
    Let_cont_non_recursive k
      (loop_calls_in_handler my_closure params_arity ret exn self h)
      (loop_calls my_closure params_arity ret exn self body)
  | Let_cont_recursive handlers body =>
    Let_cont_recursive
      (map
         (fun '(k, h) =>
            (k, loop_calls_in_handler my_closure params_arity ret exn self h))
         handlers)
      (loop_calls my_closure params_arity ret exn self body)
  | Apply ap =>
    if is_self_tail_call my_closure params_arity ret exn ap
    then Apply_cont (Apply_cont_expr self (ap_args ap) None)
    else e
  | Apply_cont _ | Switch _ _ | Invalid => e
  end
with loop_calls_in_handler (my_closure : variable) (params_arity : arity)
    (ret exn self : continuation) (h : continuation_handler)
    : continuation_handler :=
  match h with
  | Handler params metadata handler =>
    Handler params metadata
      (loop_calls my_closure params_arity ret exn self handler)
  end.

(* No [Let], [Let_set_of_closures] or handler of the expression binds
   [my_closure]; no [Let_cont] binds [ret], [exn] or [self]; and [self]
   is not a continuation of any [Apply], nor the continuation or the
   name in the trap action of any [Apply_cont] or arm of a [Switch]. *)
Fixpoint loop_safe (my_closure : variable) (ret exn self : continuation)
    (e : expr) : bool :=
  match e with
  | Let x _ _ body =>
    negb (Pos.eqb x my_closure) && loop_safe my_closure ret exn self body
  | Let_set_of_closures xs _ _ body =>
    negb (among my_closure xs) && loop_safe my_closure ret exn self body
  | Let_static _ body => loop_safe my_closure ret exn self body
  | Let_cont_non_recursive k h body =>
    negb (Pos.eqb k ret) && negb (Pos.eqb k exn) && negb (Pos.eqb k self)
    && loop_safe_handler my_closure ret exn self h
    && loop_safe my_closure ret exn self body
  | Let_cont_recursive handlers body =>
    forallb
      (fun '(k, h) =>
         negb (Pos.eqb k ret) && negb (Pos.eqb k exn) && negb (Pos.eqb k self)
         && loop_safe_handler my_closure ret exn self h)
      handlers
    && loop_safe my_closure ret exn self body
  | Apply ap =>
    negb (Pos.eqb (ap_continuation ap) self)
    && negb (Pos.eqb (ap_exn_continuation ap) self)
  | Apply_cont ac => negb (among self (apply_cont_continuations ac))
  | Switch _ arms =>
    forallb
      (fun arm => negb (among self (apply_cont_continuations (snd arm))))
      arms
  | Invalid => true
  end
with loop_safe_handler (my_closure : variable) (ret exn self : continuation)
    (h : continuation_handler) : bool :=
  match h with
  | Handler params _ handler =>
    negb (among my_closure params)
    && loop_safe my_closure ret exn self handler
  end.

(* ======================================================================== *)
(* Code                                                                     *)
(* ======================================================================== *)

(* The handler of [self]: the body of the code with its self tail calls made
   jumps, under the parameters of the code with their kinds and subkinds. It
   is not an exception handler, and the jumps have no trap action. *)
Definition loop_handler (self : continuation) (c : code)
    : continuation_handler :=
  Handler (code_params c)
    {| hm_params_kinds := code_params_kinds c;
       hm_params_subkinds := code_params_subkinds c;
       hm_is_exn_handler := false |}
    (loop_calls (code_my_closure c) (code_params_arity c)
       (code_return_continuation c) (code_exn_continuation c) self
       (code_body c)).

(* The code with the loop for its body, and nothing else changed. *)
Definition looped_code (self : continuation) (c : code) : code :=
  match c with
  | Code params my_closure ret exn metadata _ =>
    Code params my_closure ret exn metadata
      (Let_cont_recursive [(self, loop_handler self c)]
         (Apply_cont (Apply_cont_expr self (map Var params) None)))
  end.

(* Loopable code uses [my_closure], so that a call binds it to the callee,
   and its parameters are distinct. The model takes a tuple apart in a call
   of tupled code (FlambdaSemanticsCallSpec.arguments_for_code), and a jump
   passes
   its arguments unchanged, so [loopable] rejects tupled code. *)

Definition loopable (self : continuation) (c : code) : bool :=
  let looped :=
    loop_calls (code_my_closure c) (code_params_arity c)
      (code_return_continuation c) (code_exn_continuation c) self
      (code_body c)
  in
  code_is_my_closure_used c
  && negb (among (code_my_closure c) (code_params c))
  && distinct (code_params c)
  && negb (Pos.eqb self (code_return_continuation c))
  && negb (Pos.eqb self (code_exn_continuation c))
  && loop_safe (code_my_closure c) (code_return_continuation c)
       (code_exn_continuation c) self (code_body c)
  && cont_free_b self looped
  && negb (code_is_tupled c).

Definition loopify_code (self : continuation) (c : code) : code :=
  if loopable self c then looped_code self c else c.

(* ======================================================================== *)
(* The pass                                                                 *)
(* ======================================================================== *)

(* The code to loopify, each with the name for its [self]. *)
Definition loopified : Type := list (code_id * continuation).

Definition loopify_binding (G : loopified) (binding : static_binding)
    : static_binding :=
  match binding with
  | Bind_code id c =>
    match lookup id G with
    | Some self => Bind_code id (loopify_code self c)
    | None => binding
    end
  | Bind_deleted_code _ | Bind_symbol _ _ => binding
  end.

(* [loopify_unit] rewrites the listed code bindings that pass [loopable]. It
   skips bindings inside code and inside recursive handlers: a call of code
   whose body binds statics is undefined (FlambdaSemanticsCallSpec.call_code),
   as is a
   recursive [Let_cont] one of whose handlers binds statics
   (FlambdaSemanticsLetContSpec.rule_let_cont_recursive). *)
Fixpoint loopify_unit (G : loopified) (e : expr) : expr :=
  match e with
  | Let x kind d body => Let x kind d (loopify_unit G body)
  | Let_set_of_closures xs decls slots body =>
    Let_set_of_closures xs decls slots (loopify_unit G body)
  | Let_static bindings body =>
    Let_static (map (loopify_binding G) bindings) (loopify_unit G body)
  | Let_cont_non_recursive k (Handler params metadata handler) body =>
    Let_cont_non_recursive k
      (Handler params metadata (loopify_unit G handler))
      (loopify_unit G body)
  | Let_cont_recursive handlers body =>
    Let_cont_recursive handlers (loopify_unit G body)
  | Apply _ | Apply_cont _ | Switch _ _ | Invalid => e
  end.

Definition loopify_unit_refines_statement : Prop :=
  ∀ (G : loopified) (e : expr), expr_refines e (loopify_unit G e).
