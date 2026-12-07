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


(* Type-based simplification with [Switch] pruning commutes with renaming.

   This file is to be reviewed: what is asked of the function that
   rewrites a [Switch] ([switch_rewrite_equivariant]), and the
   statements.

   [simplify_expr_pruning] (FlambdaSimplifyPruningSpec.v) takes a
   function [prune] that may rewrite a [Switch], a typing environment, a
   boolean and a term. If [prune] commutes with renaming
   ([switch_rewrite_equivariant]), simplifying the renamed term in the
   renamed environment gives the original result renamed, with the same
   boolean in both calls. The function of FlambdaSimplifySwitchSpec.v
   that removes the arms which a meet excludes has this property when
   its meet commutes with renaming. This holds for [meet_to_prove] with
   the join that forgets (FlambdaMeetRenameSpec.v). Thus
   [prune_by_types] commutes with renaming for every fuel.

   Renaming leaves unchanged the tests that keep the boolean true at a
   [Let], a [Let_static] and a handler simplified under the environment
   of the sole application of its continuation. At a [Switch], [prune]
   is called only if the boolean is true, the types pass [types_fit_b]
   and the scrutinee may occur in a term. Renaming preserves these
   tests.

   The README.md of middle_end/flambda2/rocq/ explains the terms renaming
   and commutes with renaming. Nothing is trusted here. The proofs are in
   FlambdaSimplifyPruningRenamingProofs.v. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList OxCamlOption.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaContainerTypesSpec FlambdaSemanticsSpec FlambdaNominalSpec
  FlambdaValidatorEquivarianceSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar FlambdaTypingEnv
  FlambdaMeet FlambdaMeetSpec FlambdaTypeRenameSpec FlambdaEnvRenameSpec
  FlambdaMeetRenameSpec FlambdaSimplifyPrimitivesSpec FlambdaSimplifyPassSpec
  FlambdaSimplifyPruningSpec.
From OxCamlFlambda2Types Require FlambdaSimplifySwitchSpec.
Import ListNotations.

(* ======================================================================== *)
(* A function that rewrites a [Switch]                                      *)
(* ======================================================================== *)

(* With the environment, scrutinee and arms renamed, [prune] returns its
   original result renamed, or [None] if it returned [None].
   [rename_arms] renames the arms as [rename_expr] does at a [Switch]. *)
Definition switch_rewrite_equivariant (prune : switch_rewrite) : Prop :=
  ∀ (r : renaming) (tenv : Typing_env.t) (scrutinee : simple)
    (arms : list (Z * apply_cont)),
    prune (rename_typing_env r tenv) (rename_simple r scrutinee)
      (FlambdaSimplifySwitchSpec.rename_arms r arms)
    = option_map (rename_expr r) (prune tenv scrutinee arms).

(* The function that removes the arms which a meet excludes commutes
   with renaming in this way, for a meet that commutes with renaming. *)
Definition simplify_switch_rewrite_equivariant_statement : Prop :=
  ∀ meet : meet_function,
    meet_function_equivariant meet ->
    switch_rewrite_equivariant
      (FlambdaSimplifySwitchSpec.simplify_switch meet).

(* So does the function that rewrites no [Switch]. *)
Definition no_pruning_equivariant_statement : Prop :=
  switch_rewrite_equivariant no_pruning.

(* ======================================================================== *)
(* The tests                                                                *)
(* ======================================================================== *)

(* The tests of FlambdaSimplifyPruningSpec.v at a [Switch], a [Let] and a
   [Let_static] give the same answer for the renamed environment and
   term. *)

Definition types_fit_b_equivariant_statement : Prop :=
  ∀ (r : renaming) (tenv : Typing_env.t),
    types_fit_b (rename_typing_env r tenv) = types_fit_b tenv.

Definition alias_keeps_fit_equivariant_statement : Prop :=
  ∀ (r : renaming) (tenv : Typing_env.t) (e1 e2 : simple)
    (kind : flambda_kind),
    alias_keeps_fit (rename_typing_env r tenv) (rename_simple r e1)
      (rename_simple r e2) kind
    = alias_keeps_fit tenv e1 e2 kind.

Definition equation_keeps_fit_equivariant_statement : Prop :=
  ∀ (r : renaming) (tenv : Typing_env.t) (n : name) (ty : flambda_type),
    equation_keeps_fit (rename_typing_env r tenv) (rename_name r n)
      (rename_type r ty)
    = equation_keeps_fit tenv n ty.

Definition let_keeps_fit_equivariant_statement : Prop :=
  ∀ (r : renaming) (tenv : Typing_env.t) (x : variable)
    (defining_expr : named),
    let_keeps_fit (rename_typing_env r tenv) (rename_variable r x)
      (rename_named r defining_expr)
    = let_keeps_fit tenv x defining_expr.

Definition statics_keep_fit_equivariant_statement : Prop :=
  ∀ (r : renaming) (tenv : Typing_env.t) (bindings : list static_binding),
    statics_keep_fit (rename_typing_env r tenv)
      (map (rename_static_binding r) bindings)
    = statics_keep_fit tenv bindings.

(* ======================================================================== *)
(* Where a continuation is applied                                          *)
(* ======================================================================== *)

(* The tests of the section "Where a continuation is applied" of
   FlambdaSimplifyPruningSpec.v give the same answer for the renamed
   environments and terms. *)

Definition arm_env_keeps_fit_equivariant_statement : Prop :=
  ∀ (r : renaming) (tenv : Typing_env.t) (scrutinee : simple) (d : Z),
    arm_env_keeps_fit (rename_typing_env r tenv) (rename_simple r scrutinee) d
    = arm_env_keeps_fit tenv scrutinee d.

Definition use_env_keeps_fit_equivariant_statement : Prop :=
  ∀ (r : renaming) (scope tenv : Typing_env.t) (params : list variable)
    (metadata : handler_metadata) (args : list simple),
    use_env_keeps_fit (rename_typing_env r scope) (rename_typing_env r tenv)
      (map (rename_variable r) params) metadata (map (rename_simple r) args)
    = use_env_keeps_fit scope tenv params metadata args.

Definition leaf_uses_keep_fit_equivariant_statement : Prop :=
  ∀ (r : renaming) (tenv : Typing_env.t) (k : continuation) (e : expr),
    leaf_uses_keep_fit (rename_typing_env r tenv) (rename_continuation r k)
      (rename_expr r e)
    = leaf_uses_keep_fit tenv k e.

Definition let_env_keeps_fit_equivariant_statement : Prop :=
  ∀ (r : renaming) (tenv : Typing_env.t) (x : variable)
    (declared : flambda_kind) (defining_expr : named),
    let_env_keeps_fit (rename_typing_env r tenv) (rename_variable r x)
      declared (rename_named r defining_expr)
    = let_env_keeps_fit tenv x declared defining_expr.

Definition find_use_keeps_fit_equivariant_statement : Prop :=
  ∀ (r : renaming) (scope tenv : Typing_env.t) (k : continuation)
    (h : continuation_handler) (body : expr),
    find_use_keeps_fit (rename_typing_env r scope) (rename_typing_env r tenv)
      (rename_continuation r k) (rename_handler r h) (rename_expr r body)
    = find_use_keeps_fit scope tenv k h body.

Definition gather_uses_keeps_fit_equivariant_statement : Prop :=
  ∀ (r : renaming) (tenv : Typing_env.t) (k : continuation)
    (h : continuation_handler) (body : expr),
    gather_uses_keeps_fit (rename_typing_env r tenv)
      (rename_continuation r k) (rename_handler r h) (rename_expr r body)
    = gather_uses_keeps_fit tenv k h body.

Definition find_one_use_keeps_fit_equivariant_statement : Prop :=
  ∀ (r : renaming) (tenv : Typing_env.t) (k : continuation)
    (h : continuation_handler) (body : expr),
    find_one_use_keeps_fit (rename_typing_env r tenv)
      (rename_continuation r k) (rename_handler r h) (rename_expr r body)
    = find_one_use_keeps_fit tenv k h body.

(* ======================================================================== *)
(* The function                                                             *)
(* ======================================================================== *)

Definition simplify_switch_pruning_equivariant_statement : Prop :=
  ∀ (prune : switch_rewrite) (r : renaming) (tenv : Typing_env.t)
    (fit : bool) (scrutinee : simple) (arms : list (Z * apply_cont)),
    switch_rewrite_equivariant prune ->
    simplify_switch_pruning prune (rename_typing_env r tenv) fit
      (rename_simple r scrutinee)
      (FlambdaSimplifySwitchSpec.rename_arms r arms)
    = rename_expr r (simplify_switch_pruning prune tenv fit scrutinee arms).

Definition simplify_expr_pruning_equivariant_statement : Prop :=
  ∀ (prune : switch_rewrite) (r : renaming) (tenv : Typing_env.t)
    (fit : bool) (e : expr),
    switch_rewrite_equivariant prune ->
    simplify_expr_pruning prune (rename_typing_env r tenv) fit
      (rename_expr r e)
    = rename_expr r (simplify_expr_pruning prune tenv fit e).

(* From the empty typing environment, the rewrite commutes with renaming
   if [prune] does. *)
Definition simplify_by_types_pruning_equivariant_statement : Prop :=
  ∀ prune : switch_rewrite,
    switch_rewrite_equivariant prune ->
    rewrite_equivariant (simplify_by_types_pruning prune).

(* So is the function with [meet_to_prove], whatever the fuel, for a join
   that commutes with renaming. *)
Definition simplify_by_types_pruning_with_equivariant_statement : Prop :=
  ∀ (join : join_scoped_envs) (fuel : nat),
    join_scoped_envs_equivariant join ->
    rewrite_equivariant (simplify_by_types_pruning_with join fuel).

(* So is [prune_by_types], which uses the join that forgets, with no
   premise. *)
Definition prune_by_types_equivariant_statement : Prop :=
  ∀ fuel : nat, rewrite_equivariant (prune_by_types fuel).
