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

(* The rewrites of the validation keep scope.

   This file is to be reviewed: the statements.

   The README.md of middle_end/flambda2/rocq/ explains the terms keeps
   scope, closed code, the validation, normalisation and round. If two
   rewrites keep scope and each commutes with renaming up to the names it
   makes, their composition commutes with renaming up to the names it
   makes ([equivariant_up_to_compose_statement],
   FlambdaValidatorEquivarianceSpec.v).

   If [expr_eqb [] []] accepts two terms and the code of the first is
   closed, the code of the second is closed, and every variable or
   continuation free in the second is free in the first
   ([expr_eqb_keeps_scope_statement]). The other statements say that
   individual rewrites used in a round of the validation keep scope, one
   statement to a rewrite. A normalisation that keeps its candidate only
   where the comparison accepts it, as [rename_apart_avoiding] does, keeps
   scope for that reason alone.

   The only premise on a term is that its code is closed. Without it, the
   comparison accepts a pair whose second term has a free variable that
   the first does not have ([expr_eqb_open_code_statement],
   FlambdaCompareAlphaSpec.v).

   Nothing is trusted here. The proofs are in FlambdaKeepsScopeProofs.v. *)

From Stdlib Require Import ZArith List.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaContainerTypesSpec
  FlambdaSemanticsSpec FlambdaBindersSpec FlambdaCompareSpec
  FlambdaNormaliseSpec FlambdaBlockLoadSpec FlambdaCseSpec
  FlambdaMadeLengthsSpec
  FlambdaIdentitiesSpec FlambdaMergeSwitchesSpec FlambdaRenameApartSpec
  FlambdaStaticsOrderSpec
  FlambdaUnboxSpec FlambdaUnusedContsSpec FlambdaUnusedStaticsSpec
  FlambdaValidateSpec FlambdaValidatorEquivarianceSpec.
From OxCamlFlambda2Types Require Import FlambdaAliasesSpec.
Import ListNotations.

(* ======================================================================== *)
(* The comparison                                                           *)
(* ======================================================================== *)

Definition expr_eqb_keeps_scope_statement : Prop :=
  ∀ e e' : expr,
    code_closed e = true ->
    expr_eqb [] [] e e' = true ->
    code_closed e' = true
    ∧ (∀ x : variable,
        among x (free_variables_of_expr e') = true ->
        among x (free_variables_of_expr e) = true)
    ∧ (∀ k : continuation,
        among k (free_continuations_of_expr e') = true ->
        among k (free_continuations_of_expr e) = true).

(* ======================================================================== *)
(* The rewrites of a round of the term before                               *)
(* ======================================================================== *)

(* The pass that gives every binder a name of its own keeps scope,
   whatever the continuations that the new names must avoid. *)
Definition rename_apart_avoiding_keeps_scope_statement : Prop :=
  ∀ avoid : list continuation, keeps_scope (rename_apart_avoiding avoid).

Definition rename_apart_keeps_scope_statement : Prop :=
  keeps_scope rename_apart.

(* The rewrites of a round for the bodies of code. They need to know
   nothing of where they are applied. *)
Definition fold_constants_keeps_scope_statement : Prop :=
  keeps_scope fold_constants.

Definition collapse_switches_keeps_scope_statement : Prop :=
  keeps_scope collapse_switches.

Definition merge_switches_keeps_scope_statement : Prop :=
  keeps_scope merge_switches.

Definition remove_unused_conts_keeps_scope_statement : Prop :=
  keeps_scope remove_unused_conts.

Definition remove_unused_lets_keeps_scope_statement : Prop :=
  keeps_scope remove_unused_lets.

(* For every list of variables taken to be in scope, with their
   kinds. *)
Definition remove_unused_defined_lets_keeps_scope_statement : Prop :=
  ∀ kinds : kinds_in_scope, keeps_scope (remove_unused_defined_lets kinds).

Definition apply_identities_keeps_scope_statement : Prop :=
  keeps_scope apply_identities.

Definition inline_tail_conts_keeps_scope_statement : Prop :=
  keeps_scope inline_tail_conts.

Definition thread_switches_keeps_scope_statement : Prop :=
  keeps_scope thread_switches.

(* The rewrites that tidy the static bindings. *)
Definition drop_deleted_code_keeps_scope_statement : Prop :=
  keeps_scope drop_deleted_code.

Definition merge_statics_keeps_scope_statement : Prop :=
  keeps_scope merge_statics.

(* A rewrite that keeps scope, taken into the bodies of code. *)
Definition rewrite_code_keeps_scope_statement : Prop :=
  ∀ f : expr -> expr, keeps_scope f -> keeps_scope (rewrite_code f).

(* The rewrites that use what is known of the variables and the
   symbols, as the validation runs them: with nothing known at the
   start. *)
Definition load_known_blocks_keeps_scope_statement : Prop :=
  keeps_scope load_known_blocks.

Definition unbox_known_numbers_keeps_scope_statement : Prop :=
  keeps_scope unbox_known_numbers.

Definition share_known_primitives_keeps_scope_statement : Prop :=
  keeps_scope share_known_primitives.

Definition fold_made_lengths_keeps_scope_statement : Prop :=
  keeps_scope fold_made_lengths.

Definition follow_aliases_keeps_scope_statement : Prop :=
  keeps_scope (follow_aliases []).
