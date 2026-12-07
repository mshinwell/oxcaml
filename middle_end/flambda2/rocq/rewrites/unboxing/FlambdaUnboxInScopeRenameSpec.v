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


(* Renaming and scope for the rewrites of FlambdaUnboxInScopeSpec.v.

   This file is to be reviewed: [equivariant_where_known],
   [keeps_scope_where_known] and the statements.

   In these statements [rewrite_code_in_scope] and
   [rewrite_rec_handlers_in_scope] start with facts about symbols alone
   ([symbols_only]). The facts they pass to the given rewrite mention no
   variable. Renaming leaves those facts unchanged
   ([symbols_only_renamed_statement]), including the facts gathered from a
   group of static bindings ([symbols_under_statics_renamed_statement]).
   If the given rewrite commutes with renaming for all facts about symbols
   alone, so do the two rewrites. The same implication holds for keeping
   scope.

   Three rewrites that take what is known keep scope given facts about
   symbols alone: [unbox_variants_knowing], which unboxes the parameters of
   continuations, [unbox_loops_knowing], which unboxes the reads of a loop,
   and [unbox_together_knowing], which unboxes the boxed numbers that
   continuations pass to one another. FlambdaUnboxVariantsRenameSpec.v
   states that each commutes with renaming when what is known is renamed
   with the term. The validation uses the two rewrites in its round
   [normalise_params_round] (FlambdaValidateSpec.v).

   The README.md of middle_end/flambda2/rocq/ explains what it is to
   commute with renaming and to keep scope. The proofs are in
   FlambdaUnboxInScopeRenameProofs.v. *)

From Stdlib Require Import ZArith List.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaNominalSpec
  FlambdaValidatorEquivarianceSpec FlambdaUnboxParamsSpec
  FlambdaUnboxParamsRenameSpec FlambdaUnboxVariantsSpec
  FlambdaUnboxInScopeSpec FlambdaUnboxLoopsSpec FlambdaUnboxTogetherSpec.
Import ListNotations.

(* A rewrite that takes what is known commutes with renaming whenever
   what it is given is of symbols alone. *)
Definition equivariant_where_known (f : facts -> expr -> expr) : Prop :=
  ∀ known : facts, symbols_only known -> rewrite_equivariant (f known).

(* Such a rewrite keeps scope whenever what it is given is of symbols
   alone. *)
Definition keeps_scope_where_known (f : facts -> expr -> expr) : Prop :=
  ∀ known : facts, symbols_only known -> keeps_scope (f known).

(* What is known of symbols alone is not changed by a renaming. *)
Definition symbols_only_renamed_statement : Prop :=
  ∀ (r : renaming) (known : facts),
    symbols_only known -> rename_facts r known = known.

(* What is known of the symbols of a group of static bindings is the same
   for the group renamed. *)
Definition symbols_under_statics_renamed_statement : Prop :=
  ∀ (r : renaming) (known : facts) (bindings : list static_binding),
    symbols_under_statics known (map (rename_static_binding r) bindings)
    = symbols_under_statics known bindings.

Definition rewrite_code_in_scope_equivariant_statement : Prop :=
  ∀ f : facts -> expr -> expr,
    equivariant_where_known f ->
    equivariant_where_known (rewrite_code_in_scope f).

Definition rewrite_rec_handlers_in_scope_equivariant_statement : Prop :=
  ∀ f : facts -> expr -> expr,
    equivariant_where_known f ->
    equivariant_where_known (rewrite_rec_handlers_in_scope f).

Definition rewrite_code_in_scope_keeps_scope_statement : Prop :=
  ∀ f : facts -> expr -> expr,
    keeps_scope_where_known f ->
    keeps_scope_where_known (rewrite_code_in_scope f).

Definition rewrite_rec_handlers_in_scope_keeps_scope_statement : Prop :=
  ∀ f : facts -> expr -> expr,
    keeps_scope_where_known f ->
    keeps_scope_where_known (rewrite_rec_handlers_in_scope f).

Definition unbox_variants_knowing_symbols_keeps_scope_statement : Prop :=
  keeps_scope_where_known unbox_variants_knowing.

Definition unbox_loops_knowing_symbols_keeps_scope_statement : Prop :=
  keeps_scope_where_known unbox_loops_knowing.

Definition unbox_together_knowing_symbols_keeps_scope_statement : Prop :=
  keeps_scope_where_known unbox_together_knowing.
