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

(* The rewrites of the validation for loops keep scope.

   This file is to be reviewed: the statements.

   The README.md of middle_end/flambda2/rocq/ explains the terms keeps
   scope, closed code, the validation, a round and the term before.

   Each statement says that one rewrite keeps scope. The validation
   applies [loopify_unit] to the term before if its first comparison
   fails, and uses [sink_conts_to_uses] between normalisation and
   tidying.

   Three rewrites put a variable where it was not, and keep scope
   because the variable is free already where they take it from:
   [bind_aliased_params] binds a parameter, at the start of its handler,
   to the argument that every application in the body of the [Let_cont]
   gives it; [forward_applications] and [forward_to_arms] give an
   application the arguments of the [Apply_cont] of its handler, or of
   an arm of the handler's [Switch], with the application's own
   arguments put for the parameters. [share_handlers] makes a handler
   apply a continuation bound around it.

   Nothing is trusted here. The proofs are in
   FlambdaLoopsScopeProofs.v, which needs no review. *)

From Stdlib Require Import ZArith List.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaContainerTypesSpec
  FlambdaSemanticsSpec FlambdaBindersSpec FlambdaNormaliseSpec
  FlambdaDeadParamsSpec FlambdaForwardSpec FlambdaForwardArmSpec
  FlambdaLoopAliasesSpec
  FlambdaLoopLetsSpec FlambdaLoopifySpec FlambdaParamAliasesSpec
  FlambdaRecHandlersSpec FlambdaShortcutSpec FlambdaSameHandlersSpec
  FlambdaSinkContsSpec FlambdaSinkUsesSpec
  FlambdaUnusedParamsSpec FlambdaValidatorEquivarianceSpec.
From OxCamlFlambda2Types Require Import FlambdaAliasesSpec.
Import ListNotations.

(* The next seven statements are of rewrites that a round applies as
   they are. *)
Definition sink_let_conts_keeps_scope_statement : Prop :=
  keeps_scope sink_let_conts.

Definition shortcut_switches_keeps_scope_statement : Prop :=
  keeps_scope shortcut_switches.

Definition share_handlers_keeps_scope_statement : Prop :=
  keeps_scope share_handlers.

Definition drop_unused_params_keeps_scope_statement : Prop :=
  keeps_scope drop_unused_params.

Definition drop_dead_params_keeps_scope_statement : Prop :=
  keeps_scope drop_dead_params.

Definition bind_aliased_params_keeps_scope_statement : Prop :=
  keeps_scope bind_aliased_params.

Definition forward_applications_keeps_scope_statement : Prop :=
  keeps_scope forward_applications.

(* The same pass keeps scope with or without the forwarding of calls,
   which [calls] chooses (FlambdaForwardSpec.forward_applications_with). *)
Definition forward_applications_with_keeps_scope_statement : Prop :=
  ∀ calls : bool, keeps_scope (forward_applications_with calls).

(* [forward_to_arms] may make an application go to an arm of the
   [Switch] of its handler when the argument that the [Switch] tests is
   a naked immediate constant. This form does not check the kinds. *)
Definition forward_to_arms_keeps_scope_statement : Prop :=
  keeps_scope forward_to_arms.

(* The statement holds for every list [kinds] of the variables taken to
   be in scope, with their kinds. *)
Definition remove_unused_defined_lets_in_loops_keeps_scope_statement : Prop :=
  ∀ kinds : kinds_in_scope,
    keeps_scope (remove_unused_defined_lets_in_loops kinds).

(* Following aliases keeps scope as a round applies it, from the empty
   typing environment. *)
Definition follow_aliases_in_loops_keeps_scope_statement : Prop :=
  keeps_scope (follow_aliases_in_loops []).

(* A rewrite that keeps scope, applied to the handlers of the recursive
   continuations, keeps scope. *)
Definition rewrite_rec_handlers_keeps_scope_statement : Prop :=
  ∀ f : expr -> expr, keeps_scope f -> keeps_scope (rewrite_rec_handlers f).

(* [sink_conts_to_uses] moves a non-recursive continuation down past
   the bindings under it. *)
Definition sink_conts_to_uses_keeps_scope_statement : Prop :=
  keeps_scope sink_conts_to_uses.

(* The statement holds for every list [G] of the code ids to make into
   loops, each with the name of the continuation of its loop. *)
Definition loopify_unit_keeps_scope_statement : Prop :=
  ∀ G : loopified, keeps_scope (loopify_unit G).
