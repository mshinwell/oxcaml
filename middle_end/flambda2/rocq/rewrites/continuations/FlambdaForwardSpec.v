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

(* This pass can bypass a handler that only applies another continuation.
   It is a normalisation that refines (middle_end/flambda2/rocq/README.md).

   This file is to be reviewed: [forward_applications_with],
   [forward_applications] and what they are made of, which are
   extracted and run by the validation of
   middle_end/flambda2/tests/semantics/, and the statements.

   Simplify records a shortcut for a non-recursive continuation that it does not
   inline if it is not an exception handler and its rebuilt handler is one
   [Apply_cont] without a trap action (simplify/simplify_let_cont_expr.ml,
   [Shortcut_to], [Upwards_env.add_continuation_shortcut];
   simplify/continuation_shortcut.ml, [apply] and [to_alias];
   simplify/expr_builder.ml, [apply_continuation_shortcuts],
   [apply_continuation_aliases] and [rewrite_fixed_arity_apply]). A [Switch] arm
   with no arguments or trap action that jumps to a known handler with no
   parameters takes the handler's [Apply_cont] if that application is its whole
   body (simplify/simplify_switch_expr.ml, [rebuild_arm]).

   [forward_applications_with] looks for applications to forward outside
   code bodies. With [calls] true it also looks for calls whose return
   handler passes on its parameters unchanged and in order. The calls of
   the term before are forwarded once its rounds are over, and only if the
   term after has no call left that the pass would forward
   (FlambdaValidateSpec.with_returns): Simplify leaves a call that returns
   to a handler that ends a region, which the model does not have, and the
   validation cannot forward it in the term after by an equivalence.

   The statements say that the result refines the term under all
   environments, whether the calls are forwarded or not. Forwarding can
   skip the evaluation of a discarded argument or a return handler's checks
   on the number and kinds of results. The machine does not execute trap
   actions. The proofs are in FlambdaForwardProofs.v. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaContainerTypesSpec
  FlambdaSemanticsSpec FlambdaNormaliseSpec FlambdaParamAliasesSpec.
Import ListNotations.

(* ======================================================================== *)
(* Where an application goes                                                *)
(* ======================================================================== *)

(* Whether a [Let_cont] binds the continuation anywhere in the expression,
   outside the bodies of code. Such a binding need not enclose a use. *)
Fixpoint binds_cont (k : continuation) (e : expr) : bool :=
  match e with
  | Let _ _ _ body | Let_set_of_closures _ _ _ body | Let_static _ body =>
    binds_cont k body
  | Let_cont_non_recursive k' h body =>
    Pos.eqb k k' || binds_cont_in_handler k h || binds_cont k body
  | Let_cont_recursive handlers body =>
    existsb (fun '(k', h) => Pos.eqb k k' || binds_cont_in_handler k h)
      handlers
    || binds_cont k body
  | Apply _ | Apply_cont _ | Switch _ _ | Invalid => false
  end
with binds_cont_in_handler (k : continuation) (h : continuation_handler)
    : bool :=
  match h with
  | Handler _ _ handler => binds_cont k handler
  end.

(* A [Simple] with the arguments put for the parameters. *)
Definition subst_simple (params : list variable) (args : list simple)
    (s : simple) : simple :=
  match s with
  | Var x =>
    match lookup x (combine params args) with
    | Some arg => arg
    | None => s
    end
  | Symbol _ | Const _ => s
  end.

(* The [Apply_cont] of a handler, for an application of its continuation
   to the arguments given. *)
Definition forwarded (params : list variable) (args : list simple)
    (target : apply_cont) : apply_cont :=
  Apply_cont_expr (ac_continuation target)
    (map (subst_simple params args) (ac_args target))
    (ac_trap_action target).

(* The continuations in scope, the most recently bound first, each with the
   parameters and the [Apply_cont] of its handler if its applications may go
   where the handler goes, and with [None] otherwise. *)
Definition forwards : Type :=
  list (continuation * option (list variable * apply_cont)).

Definition forward_of (F : forwards) (k : continuation)
    : option (list variable * apply_cont) :=
  match lookup k F with
  | Some entry => entry
  | None => None
  end.

(* An [Apply_cont] made to go where the handler of its continuation goes,
   if neither has a trap action. FlambdaForwardJumpsSpec.forward_jumps is
   made of it. *)
Definition forward_apply_cont (F : forwards) (ac : apply_cont) : apply_cont :=
  match forward_of F (ac_continuation ac) with
  | Some (params, target) =>
    if
      Nat.eqb (length (ac_args ac)) (length params)
      && no_trap_action ac && no_trap_action target
    then forwarded params (ac_args ac) target
    else ac
  | None => ac
  end.

(* The same with a trap action given, in place of that of the handler. *)
Definition forwarded_keeping (action : option trap_action)
    (params : list variable) (args : list simple) (target : apply_cont)
    : apply_cont :=
  Apply_cont_expr (ac_continuation target)
    (map (subst_simple params args) (ac_args target))
    action.

(* An [Apply_cont] made to go where the handler of its continuation
   goes, if the [Apply_cont] of the handler has no trap action. It
   keeps its own trap action, if it has one. *)
Definition forward_apply_cont_keeping (F : forwards) (ac : apply_cont)
    : apply_cont :=
  match forward_of F (ac_continuation ac) with
  | Some (params, target) =>
    if Nat.eqb (length (ac_args ac)) (length params) && no_trap_action target
    then forwarded_keeping (ac_trap_action ac) params (ac_args ac) target
    else ac
  | None => ac
  end.

(* The same for an arm of a [Switch]; and a goto to a continuation of no
   parameters goes where the handler goes whatever the trap action of
   the handler. *)
Definition forward_arm (F : forwards) (ac : apply_cont) : apply_cont :=
  match forward_of F (ac_continuation ac), ac_args ac with
  | Some ([], target), [] =>
    if no_trap_action ac
    then forwarded [] [] target
    else forward_apply_cont_keeping F ac
  | _, _ => forward_apply_cont_keeping F ac
  end.

(* Whether the arguments are the parameters, in their order. *)
Fixpoint passes_on (params : list variable) (args : list simple) : bool :=
  match params, args with
  | [], [] => true
  | p :: params, Var x :: args => Pos.eqb x p && passes_on params args
  | _, _ => false
  end.

(* The continuation that a continuation is another name for: its
   handler passes its parameters on to that one as they are. *)
Definition alias_of (F : forwards) (k : continuation) : option continuation :=
  match forward_of F k with
  | Some (params, target) =>
    if no_trap_action target && passes_on params (ac_args target)
    then Some (ac_continuation target)
    else None
  | None => None
  end.

(* A call that returns to another name for a continuation ([alias_of]) is
   made to return to that continuation. Its exception continuation stays. *)
Definition forward_apply (F : forwards) (ap : apply_expr) : apply_expr :=
  match alias_of F (ap_continuation ap) with
  | Some k' =>
    Apply_expr (ap_callee ap) (ap_call_kind ap) (ap_args ap) k'
      (ap_exn_continuation ap) (ap_exn_extra_args ap) (ap_args_arity ap)
      (ap_return_arity ap)
  | None => ap
  end.

(* The parameters and the [Apply_cont] of the handler of [k], once the pass
   has been through it, if the applications of [k] may go where it goes.
   Each continuation that the [Apply_cont] names, and each variable of its
   arguments that is not a parameter, must mean in [body], the body of the
   [Let_cont] of [k], what it means in the handler. *)
(* CR-someday mshinwell: [forwarding] rejects a handler if an argument
   variable other than a parameter is bound again in [body], even if that
   binding encloses no application of [k]. *)
Definition forwarding (k : continuation) (params : list variable)
    (metadata : handler_metadata) (handler body : expr)
    : option (list variable * apply_cont) :=
  match handler with
  | Apply_cont target =>
    if
      hm_is_exn_handler metadata
      || among k (apply_cont_continuations target)
      || negb (distinct params)
      || existsb (fun j => binds_cont j body) (apply_cont_continuations target)
      || existsb
           (fun s =>
              match s with
              | Var x => negb (among x params) && binds_var x body
              | Symbol _ | Const _ => false
              end)
           (ac_args target)
    then None
    else Some (params, target)
  | Let _ _ _ _ | Let_set_of_closures _ _ _ _ | Let_static _ _
  | Let_cont_non_recursive _ _ _ | Let_cont_recursive _ _ | Apply _
  | Switch _ _ | Invalid =>
    None
  end.

(* ======================================================================== *)
(* The pass                                                                 *)
(* ======================================================================== *)

(* [calls] says whether the calls are forwarded too ([forward_apply]). The
   continuations of a recursive [Let_cont] are never forwarded. *)
Fixpoint forward_applications_under (calls : bool) (F : forwards)
    (e : expr) : expr :=
  match e with
  | Let x kind d body =>
    Let x kind d (forward_applications_under calls F body)
  | Let_set_of_closures xs decls slots body =>
    Let_set_of_closures xs decls slots (forward_applications_under calls F body)
  | Let_static bindings body =>
    Let_static bindings (forward_applications_under calls F body)
  | Let_cont_non_recursive k (Handler params metadata handler) body =>
    let handler := forward_applications_under calls F handler in
    Let_cont_non_recursive k (Handler params metadata handler)
      (forward_applications_under calls
         ((k, forwarding k params metadata handler body) :: F) body)
  | Let_cont_recursive handlers body =>
    let F := map (fun '(k, _) => (k, None)) handlers ++ F in
    Let_cont_recursive
      (map (fun '(k, h) => (k, forward_applications_in_handler calls F h))
         handlers)
      (forward_applications_under calls F body)
  | Apply ap => Apply (if calls then forward_apply F ap else ap)
  | Invalid => e
  | Apply_cont ac => Apply_cont (forward_apply_cont_keeping F ac)
  | Switch scrutinee arms =>
    Switch scrutinee (map (fun arm => (fst arm, forward_arm F (snd arm))) arms)
  end
with forward_applications_in_handler (calls : bool) (F : forwards)
    (h : continuation_handler) : continuation_handler :=
  match h with
  | Handler params metadata handler =>
    Handler params metadata (forward_applications_under calls F handler)
  end.

(* Simplify records no shortcut where it binds, by a [Let] at the head of the
   handler, a parameter that every application gives the same variable
   (simplify/simplify_let_cont_expr.ml,
   [extra_params_for_continuation_param_aliases] and [add_lets_around_handler]);
   this pass can forward those applications in the term before. Once the [Let]
   is removed, FlambdaForwardKindedSpec.forward_kinded can forward them in the
   term after by an equivalence, leaving calls unchanged. *)
Definition forward_applications_with (calls : bool) (e : expr) : expr :=
  forward_applications_under calls [] e.

(* The pass that the rounds of the term before apply: calls stay as they
   are. *)
Definition forward_applications (e : expr) : expr :=
  forward_applications_with false e.

Definition forward_applications_with_refines_statement : Prop :=
  ∀ (calls : bool) (e : expr),
    expr_refines e (forward_applications_with calls e).

Definition forward_applications_refines_statement : Prop :=
  ∀ e : expr, expr_refines e (forward_applications e).
