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


(* Unboxing continuation parameters commutes with renaming and keeps scope.

   This file is to be reviewed: [rename_facts] and the statements.

   The pass [unbox_known_params] (FlambdaUnboxParamsSpec.v) tracks known
   blocks, wrapped numbers and previous box reads in [facts]. The
   statements are:
   - [projection_of_equivariant_statement]: renaming the facts and the
     argument renames what a primitive that reads a box is known to give
     of the argument;
   - [extend_applications_equivariant_statement]: renaming the facts, the
     continuation and the expression renames the result of
     [extend_applications], which gives every application of the
     continuation one more argument; [extend_applications] fails on the
     renamed inputs exactly when it fails on the others;
   - [unbox_params_knowing_equivariant_statement]: renaming the facts and
     the term renames the result of [unbox_params_knowing], the pass
     given facts;
   - [unbox_known_params_equivariant_statement]: the pass with no facts
     ([no_facts]) commutes with renaming;
   - [unbox_known_params_keeps_scope_statement]: the pass keeps scope.

   The README.md of middle_end/flambda2/rocq/ explains the terms
   commutes with renaming and keeps scope. The proofs are in
   FlambdaUnboxParamsRenameProofs.v. *)

From Stdlib Require Import ZArith List.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaPrimitive
  FlambdaNominalSpec FlambdaBlockLoadSpec FlambdaUnboxSpec FlambdaCseSpec
  FlambdaValidatorEquivarianceSpec FlambdaUnboxParamsSpec.
Import ListNotations.

(* [rename_facts] renames each part of [facts] as the pass that keeps
   that part renames it. *)
Definition rename_facts (r : renaming) (known : facts) : facts :=
  Facts (rename_known_blocks r (facts_blocks known))
    (rename_known_numbers r (facts_numbers known))
    (rename_computed r (facts_reads known)).

Definition projection_of_equivariant_statement : Prop :=
  ∀ (r : renaming) (known : facts) (p : unary_primitive) (arg : simple),
    projection_of (rename_facts r known) p (rename_simple r arg)
    = option_map (rename_simple r) (projection_of known p arg).

Definition extend_applications_equivariant_statement : Prop :=
  ∀ (r : renaming) (known : facts) (k : continuation) (i : nat)
    (p : unary_primitive) (e : expr),
    extend_applications (rename_facts r known) (rename_continuation r k) i p
      (rename_expr r e)
    = option_map (rename_expr r) (extend_applications known k i p e).

Definition unbox_params_knowing_equivariant_statement : Prop :=
  ∀ (r : renaming) (known : facts) (e : expr),
    unbox_params_knowing (rename_facts r known) (rename_expr r e)
    = rename_expr r (unbox_params_knowing known e).

Definition unbox_known_params_equivariant_statement : Prop :=
  rewrite_equivariant unbox_known_params.

Definition unbox_known_params_keeps_scope_statement : Prop :=
  keeps_scope unbox_known_params.
