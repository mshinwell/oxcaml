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


(* The unboxing of variants commutes with renaming, and keeps scope.

   This file is to be reviewed: [rename_read] and the statements.

   The README.md of middle_end/flambda2/rocq/ explains the terms commutes
   with renaming and keeps scope. The pass [unbox_variant_params]
   (FlambdaUnboxVariantsSpec.v) compares names by equality only and makes
   no name. As FlambdaUnboxParamsRenameSpec.v does for its pass, the file
   states that the following commute with renaming, by equations that hold
   of every term:
   - [extend_applications_by], when the second function on renamed facts
     and arguments gives the renamed result of the first;
   - [take_arms], with the known numbers renamed by [rename_immediates];
   - [extend_args_certain], for both values of [variant];
   - [first_read], with its answer renamed by [rename_read];
   - [unbox_variants_knowing], with what is known renamed by
     [rename_facts], and [unbox_variant_params] ([rewrite_equivariant]);
   - [unbox_loops_knowing] and [unbox_together_knowing], which the same
     round applies after the unboxing of variants, with what is known
     renamed. That they keep scope, given what is known of symbols alone,
     is stated in FlambdaUnboxInScopeRenameSpec.v.
   It also states that [unbox_variant_params] keeps scope ([keeps_scope]).
   With [unbox_variant_params_refines_statement], the two statements about
   the pass let it stand in a round of the validation
   ([normalise_expr_params], FlambdaValidateSpec.v): the round commutes
   with renaming and keeps scope. The validation is sound and gives the
   same verdict under renaming when the code of the term before is closed.

   The proofs are in FlambdaUnboxVariantsRenameProofs.v, which needs no
   review. *)

From Stdlib Require Import ZArith List.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaKindModel FlambdaModel
  FlambdaPrimitiveModel FlambdaNominalSpec FlambdaBlockLoadSpec
  FlambdaUnboxSpec FlambdaValidatorEquivarianceSpec FlambdaUnboxParamsSpec
  FlambdaUnboxParamsRenameSpec FlambdaUnboxVariantsSpec
  FlambdaUnboxLoopsSpec FlambdaUnboxTogetherSpec.
Import ListNotations.

(* A read found by [first_read], renamed: its variable and the expression
   without its [Let]. *)
Definition rename_read (r : renaming) (found : read) : read :=
  Read (rename_variable r (read_variable found)) (read_kind found)
    (read_primitive found) (read_position found)
    (rename_expr r (read_without found)).

Definition extend_applications_by_equivariant_statement : Prop :=
  ∀ (r : renaming)
    (extend extend' : facts -> list simple -> option (list simple)),
    (∀ (known : facts) (args : list simple),
      extend' (rename_facts r known) (map (rename_simple r) args)
      = option_map (map (rename_simple r)) (extend known args)) ->
    ∀ (known : facts) (k : continuation) (e : expr),
      extend_applications_by extend' (rename_facts r known)
        (rename_continuation r k) (rename_expr r e)
      = option_map (rename_expr r) (extend_applications_by extend known k e).

(* The numbers known of variables, with the variables renamed. *)
Definition rename_immediates (r : renaming) (consts : list (variable * Z))
    : list (variable * Z) :=
  map (fun entry => (rename_variable r (fst entry), snd entry)) consts.

Definition take_arms_equivariant_statement : Prop :=
  ∀ (r : renaming) (consts : list (variable * Z)) (e : expr),
    take_arms (rename_immediates r consts) (rename_expr r e)
    = rename_expr r (take_arms consts e).

Definition extend_args_certain_equivariant_statement : Prop :=
  ∀ (r : renaming) (variant : bool) (tests params : list variable)
    (handler without : expr) (known : facts) (i : nat) (p : unary_primitive)
    (kind : flambda_kind) (args : list simple),
    extend_args_certain variant (map (rename_variable r) tests)
      (map (rename_variable r) params) (rename_expr r handler)
      (rename_expr r without) (rename_facts r known) i p kind
      (map (rename_simple r) args)
    = option_map (map (rename_simple r))
        (extend_args_certain variant tests params handler without known i p
           kind args).

Definition first_read_equivariant_statement : Prop :=
  ∀ (r : renaming) (wanted : unary_primitive -> bool)
    (params bound : list variable) (e : expr),
    first_read wanted (map (rename_variable r) params)
      (map (rename_variable r) bound) (rename_expr r e)
    = option_map (rename_read r) (first_read wanted params bound e).

Definition unbox_variants_knowing_equivariant_statement : Prop :=
  ∀ (r : renaming) (known : facts) (e : expr),
    unbox_variants_knowing (rename_facts r known) (rename_expr r e)
    = rename_expr r (unbox_variants_knowing known e).

Definition unbox_variant_params_equivariant_statement : Prop :=
  rewrite_equivariant unbox_variant_params.

Definition unbox_variant_params_keeps_scope_statement : Prop :=
  keeps_scope unbox_variant_params.

Definition unbox_loops_knowing_equivariant_statement : Prop :=
  ∀ (r : renaming) (known : facts) (e : expr),
    unbox_loops_knowing (rename_facts r known) (rename_expr r e)
    = rename_expr r (unbox_loops_knowing known e).

Definition unbox_together_knowing_equivariant_statement : Prop :=
  ∀ (r : renaming) (known : facts) (e : expr),
    unbox_together_knowing (rename_facts r known) (rename_expr r e)
    = rename_expr r (unbox_together_knowing known e).
