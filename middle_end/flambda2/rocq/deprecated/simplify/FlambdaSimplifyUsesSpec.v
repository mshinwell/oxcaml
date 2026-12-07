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


(* The handler of a continuation, rewritten under what is known where
   the continuation is applied.

   This file is to be reviewed: the statements, against
   middle_end/flambda2/simplify/join_points.ml ([compute_handler_env],
   [compute_use_env_with_ids]) and
   middle_end/flambda2/simplify/simplify_switch_expr.ml (the
   environment of an arm). The functions that the statements are about
   ([arm_env], [use_env], [leaf_uses]) are in
   FlambdaSimplifyPassSpec.v, with the function that uses them, and are
   to be reviewed there.

   Simplify goes down the body of a non-recursive [Let_cont] before its
   handler. If the continuation has a single use and it is inlinable, the
   handler is rewritten under the environment of that application.
   Otherwise it is rewritten under the join of the environments of the
   uses, or, for several uses without -flambda2-join-points, with
   parameters of unknown types ([compute_handler_env]).

   The environment of an arm of a [Switch] holds in the arm, and the
   environment made for an application holds where the handler runs. If
   the body of a [Let_cont] is an [Apply_cont] or a [Switch], the handler
   may be rewritten under the environment made for its one application,
   or under any environment assumed to have the guarantees of a join of
   those made for its applications. Nothing else is assumed.

   Unlike the compiler, [arm_env] does not use the meet: it tries to make
   the canonical element of the scrutinee an alias of the constant of the
   arm if that element is a variable of naked immediates that may occur
   in terms, and finds no arm unreachable. Simplify gives a parameter the
   type of its argument. [use_env] tries to alias it to the argument's
   canonical element only if that element may occur in terms where the
   handler is defined. Unlike Simplify's join, it does not make
   intervening variables existential. Uses are [Apply_cont]s and arms of
   a [Switch], and a use with a trap action counts as any other, though
   Simplify does not take it to be inlinable. Lifted constants and extra
   parameters and arguments are not modelled, and subkinds are ignored.

   The proofs, in FlambdaSimplifyUsesProofs.v, need no review. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList OxCamlOption.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaContainerTypesSpec FlambdaValueSpec FlambdaPrimitive
  FlambdaSemanticsSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaBindingTime FlambdaTypingEnv
  FlambdaTypingEnvSpec FlambdaTypingEnvInvariantSpec
  FlambdaTypingEnvRefinementSpec FlambdaJoinEnv FlambdaJoinSpec
  FlambdaSimplifyHandlersSpec FlambdaSimplifyPassSpec.
Import ListNotations.

Local Open Scope Z_scope.

(* ======================================================================== *)
(* The environments                                                         *)
(* ======================================================================== *)

(* If the variables strictly satisfy the environment of the [Switch] and
   the scrutinee has the value of the discriminant of the arm, they
   strictly satisfy the environment of the arm. *)
Definition arm_env_satisfied_statement : Prop :=
  ∀ (tenv : Typing_env.t) (scrutinee : simple) (d : Z) (statics : static_env)
    (vars : env),
    env_satisfies_strictly tenv statics vars ->
    eval_simple vars scrutinee = Some (Value_const (Naked_immediate d)) ->
    env_satisfies_strictly (arm_env tenv scrutinee d) statics vars.

(* If the variables of an application strictly satisfy its environment
   and the arguments have values of the kinds of the parameters, then with
   the parameters bound to those values they strictly satisfy [use_env]. *)
Definition use_env_satisfied_statement : Prop :=
  ∀ (scope tenv : Typing_env.t) (params : list variable)
    (metadata : handler_metadata) (args : list simple) (target : Typing_env.t)
    (statics : static_env) (vars : env) (vs : list value)
    (handler_vars : env),
    use_env scope tenv params metadata args = Some target ->
    env_satisfies_strictly tenv statics vars ->
    eval_simples vars args = Some vs ->
    map kind_of_value vs = hm_params_kinds metadata ->
    bind_params params vs vars = Some handler_vars ->
    env_satisfies_strictly target statics handler_vars.

(* ======================================================================== *)
(* One application                                                          *)
(* ======================================================================== *)

(* If the body applies the continuation at one place, the handler may be
   rewritten under the environment made for that application. The
   application may be in a switch arm; the model makes no join in this
   case. *)
(* CR-someday mshinwell: a sole use that stays an arm of a [Switch] with
   other arms is not inlinable for Simplify, which joins its one environment
   where this statement uses it directly. *)
Definition let_cont_handler_at_use_statement : Prop :=
  ∀ (scope tenv : Typing_env.t) (k : continuation) (params : list variable)
    (metadata : handler_metadata) (handler handler' body : expr)
    (tenv_use : Typing_env.t) (args : list simple) (target : Typing_env.t),
    leaf_uses tenv k body = Some [(tenv_use, args)] ->
    use_env scope tenv_use params metadata args = Some target ->
    expr_refines_under target handler handler' ->
    expr_refines_under tenv
      (Let_cont_non_recursive k (Handler params metadata handler) body)
      (Let_cont_non_recursive k (Handler params metadata handler') body).

(* ======================================================================== *)
(* The join of the applications                                             *)
(* ======================================================================== *)

(* The handler may be rewritten under any target with the join guarantees.
   For well-formed inputs with kinded uses, returning the source with empty
   analysis gives such a target ([join_to_source_sound_statement]). *)
Definition let_cont_handler_joined_statement : Prop :=
  ∀ (well_formed : Typing_env.t -> Prop) (A : Type) (avoid : list variable)
    (scope tenv : Typing_env.t) (k : continuation) (params : list variable)
    (metadata : handler_metadata) (handler handler' body : expr)
    (applications : list (Typing_env.t * list simple))
    (inputs : join_inputs A) (target : Typing_env.t)
    (analysis : Analysis.t A),
    leaf_uses tenv k body = Some applications ->
    handler_env tenv params metadata = Some (source inputs) ->
    Forall2
      (fun application use =>
         use_env scope (fst application) params metadata (snd application)
         = Some (snd use))
      applications (uses inputs) ->
    join_guarantees well_formed avoid inputs target analysis ->
    expr_refines_under target handler handler' ->
    expr_refines_under tenv
      (Let_cont_non_recursive k (Handler params metadata handler) body)
      (Let_cont_non_recursive k (Handler params metadata handler') body).
