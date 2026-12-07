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

(* The rounds of the validation keep scope.

   This file is to be reviewed: the statements.

   The README.md of middle_end/flambda2/rocq/ explains the terms keeps
   scope, commutes with renaming and the term before.

   The statements say that the rounds which FlambdaValidateSpec.v applies
   to the term before keep scope: the rounds of the first phase, in which
   no call is inlined, and, in the phase that inlines, the round for an
   expression, the round for the body of code, the inlining of calls and
   the round that follows the inlining. Other files of this folder state
   it of the rewrites that the rounds are made of, and
   FlambdaValidatorEquivarianceSpec.v of a whole round
   ([normalise_before_round_keeps_scope_statement]).

   The last section states that FlambdaGuardScopeSpec.guard_scope keeps
   scope, gives what the rewrite gives where the rewrite keeps scope, and
   commutes with renaming where the rewrite does. These statements are
   here because [keeps_scope] and [rewrite_equivariant] are defined after
   the validation, which runs [guard_scope].

   Nothing is trusted here. The proofs are in
   FlambdaValidateScopeProofs.v, which needs no review. *)

From Stdlib Require Import ZArith List.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaSemanticsSpec
  FlambdaNominalSpec FlambdaNormaliseSpec FlambdaInlineSiblingsSpec
  FlambdaGuardScopeSpec FlambdaValidateSpec
  FlambdaValidatorEquivarianceSpec.
Import ListNotations.

Definition normalise_expr_before_keeps_scope_statement : Prop :=
  keeps_scope normalise_expr_before.

Definition normalise_code_before_keeps_scope_statement : Prop :=
  keeps_scope normalise_code_before.

(* The rounds of the first phase, in which no call is inlined. *)
Definition normalise_expr_params_keeps_scope_statement : Prop :=
  keeps_scope normalise_expr_params.

Definition normalise_code_params_keeps_scope_statement : Prop :=
  keeps_scope normalise_code_params.

Definition normalise_params_round_keeps_scope_statement : Prop :=
  keeps_scope normalise_params_round.

(* [normalise_params_round] followed by the step that ends a round of the
   first phase ([arms_code_before_stated]), in the term and in the bodies
   of its code. *)
Definition first_phase_round_keeps_scope_statement : Prop :=
  keeps_scope first_phase_round.

(* ======================================================================== *)
(* A round of the term before                                               *)
(* ======================================================================== *)

(* The inlining of the calls of known code, as a round applies it: with no
   code known at the start, for every list [kept] of code ids whose calls
   are not inlined. *)
Definition inline_calls_keeps_scope_statement : Prop :=
  ∀ kept : list code_id, keeps_scope (inline_calls kept []).

(* The inlining, in the body of code, of the calls of the other code of
   its group. *)
Definition inline_sibling_calls_keeps_scope_statement : Prop :=
  ∀ kept : list code_id, keeps_scope (inline_sibling_calls kept).

(* A round of the term before, once its calls are inlined. *)
Definition normalise_before_inlined_keeps_scope_statement : Prop :=
  keeps_scope normalise_before_inlined.

(* ======================================================================== *)
(* A rewrite made to keep scope by a test                                   *)
(* ======================================================================== *)

(* [guard_scope] keeps scope, whatever the rewrite it is given. *)
Definition guard_scope_keeps_scope_statement : Prop :=
  ∀ f : expr -> expr, keeps_scope (guard_scope f).

(* Where the rewrite keeps scope, [guard_scope] gives what the rewrite
   gives: the test then changes no result. *)
Definition guard_scope_unchanged_statement : Prop :=
  ∀ f : expr -> expr,
    keeps_scope f -> ∀ e : expr, guard_scope f e = f e.

(* [guard_scope] commutes with renaming where the rewrite does. *)
Definition guard_scope_equivariant_statement : Prop :=
  ∀ f : expr -> expr,
    rewrite_equivariant f -> rewrite_equivariant (guard_scope f).
