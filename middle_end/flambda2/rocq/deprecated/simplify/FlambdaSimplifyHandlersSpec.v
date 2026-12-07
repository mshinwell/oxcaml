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


(* The environment under which the handler of a continuation is rewritten.

   This file is to be reviewed: the definition and the statements,
   against middle_end/flambda2/simplify/simplify_let_cont_expr.ml and
   middle_end/flambda2/simplify/env/downwards_env.ml
   ([add_parameters_with_unknown_types]).

   [handler_env tenv params metadata] is [tenv], the environment where
   the [Let_cont] is, with the parameters defined in order at the kinds
   of [metadata] and with no types. The machine applies a handler only
   to arguments of those kinds (FlambdaSemanticsApplyContSpec.apply_cont_value),
   so a handler can be rewritten under this one environment, where the
   two statements about a handler in FlambdaTypingEnvRefinementSpec.v
   ask for the rewrite under every choice of kinds.

   The compiler knows more in a handler. It rewrites the handler of a
   non-recursive [Let_cont] after the body, under the join of the
   environments at the uses of the continuation. For a recursive
   [Let_cont] it starts, as here, from the environment at the
   definition, but the invariant parameters have the join of the types
   of their arguments at the uses outside the handlers
   ([prepare_dacc_for_handlers]). An unknown type there has the subkind
   of its parameter ([unknown_with_subkind]), and lifted constants and
   the unboxing of parameters add to the environment.

   The statements: [handler_env] is satisfied where the handler runs, a
   handler of a [Let_cont] may be rewritten under it, and [handler_env]
   commutes with renaming. The README.md of middle_end/flambda2/rocq/
   explains the terms refinement and renaming. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList OxCamlOption.
From OxCamlFlambda2 Require Import FlambdaBindersSpec.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaContainerTypesSpec FlambdaValueSpec FlambdaPrimitive
  FlambdaSemanticsSpec
  FlambdaNominalSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaBindingTime FlambdaTypingEnv
  FlambdaTypingEnvSpec FlambdaTypingEnvInvariantSpec
  FlambdaTypingEnvExamplesSpec FlambdaTypingEnvRefinementSpec
  FlambdaTypeRenameSpec FlambdaEnvRenameSpec FlambdaSimplifyCodeEnvSpec.
Import ListNotations.

Local Open Scope Z_scope.

(* ======================================================================== *)
(* The environment of a handler                                             *)
(* ======================================================================== *)

(* [tenv] with the parameters added at the kinds that the handler gives
   them, or [None] where one of the tests below fails. The compiler makes
   neither test; where one fails, the handler is to be left as it is. *)
Definition handler_env (tenv : Typing_env.t) (params : list variable)
    (metadata : handler_metadata) : option Typing_env.t :=
  let kinds := hm_params_kinds metadata in
  (* CR-someday mshinwell: The satisfaction and typed rewrite statements
     require [Some]. [handler_env] gives [None] where the handler does not give
     as many kinds as it has parameters, where the parameters are not
     distinct variables that [tenv] does not bind, or where an environment
     on the way is not well formed ([define_variables_checked]). *)
  if Nat.eqb (length kinds) (length params)
  then define_variables_checked tenv (combine params kinds)
  else None.

(* Where the variables of the definition satisfy [tenv] strictly under
   [statics], binding the parameters to values of the handler's kinds
   gives variables that satisfy the answer of [handler_env] strictly. *)
Definition handler_env_satisfied_statement : Prop :=
  ∀ (tenv : Typing_env.t) (params : list variable)
    (metadata : handler_metadata) (tenv_handler : Typing_env.t)
    (statics : static_env) (vars : env) (vs : list value)
    (handler_vars : env),
    handler_env tenv params metadata = Some tenv_handler ->
    env_satisfies_strictly tenv statics vars ->
    map kind_of_value vs = hm_params_kinds metadata ->
    bind_params params vs vars = Some handler_vars ->
    env_satisfies_strictly tenv_handler statics handler_vars.

(* ======================================================================== *)
(* A handler rewritten                                                      *)
(* ======================================================================== *)

Definition let_cont_handler_typed_statement : Prop :=
  ∀ (tenv : Typing_env.t) (k : continuation) (params : list variable)
    (metadata : handler_metadata) (handler handler' body : expr)
    (tenv_handler : Typing_env.t),
    handler_env tenv params metadata = Some tenv_handler ->
    expr_refines_under tenv_handler handler handler' ->
    expr_refines_under tenv
      (Let_cont_non_recursive k (Handler params metadata handler) body)
      (Let_cont_non_recursive k (Handler params metadata handler') body).

(* This is [let_cont_handler_typed_statement] for one handler of a
   recursive [Let_cont]. Such a handler may not bind anything static, so
   the theorem assumes that the two handlers agree on whether they do. *)
Definition let_cont_recursive_handler_typed_statement : Prop :=
  ∀ (tenv : Typing_env.t)
    (before : list (continuation * continuation_handler)) (k : continuation)
    (params : list variable) (metadata : handler_metadata)
    (handler handler' : expr)
    (after : list (continuation * continuation_handler)) (body : expr)
    (tenv_handler : Typing_env.t),
    handler_env tenv params metadata = Some tenv_handler ->
    (* CR-someday mshinwell: [binds_statics] premise: the recursive case
       does not cover a rewrite that changes whether the handler binds
       anything static. *)
    binds_statics handler = binds_statics handler' ->
    expr_refines_under tenv_handler handler handler' ->
    expr_refines_under tenv
      (Let_cont_recursive
         (before ++ (k, Handler params metadata handler) :: after) body)
      (Let_cont_recursive
         (before ++ (k, Handler params metadata handler') :: after) body).

(* ======================================================================== *)
(* Renaming                                                                 *)
(* ======================================================================== *)

(* Renaming the environment and the parameters renames the environment
   of the handler. The metadata holds no variable. *)
Definition handler_env_rename_statement : Prop :=
  ∀ (r : renaming) (tenv : Typing_env.t) (params : list variable)
    (metadata : handler_metadata),
    handler_env (rename_typing_env r tenv) (map (rename_variable r) params)
      metadata
    = option_map (rename_typing_env r) (handler_env tenv params metadata).
