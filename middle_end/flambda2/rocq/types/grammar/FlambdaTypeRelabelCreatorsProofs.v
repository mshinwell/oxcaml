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


(* Proofs of the statements of FlambdaTypeRelabelCreatorsSpec.v.
   Nothing here needs review.

   The action of a renaming of symbols and code ids on a type
   ([relabel_type]) computes through each of the four functions that
   make a type. The length of the fields of a block and the domains of
   the maps of a set of closures are those of the maps relabelled, so
   that after a rewrite of these the two sides are one term. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaContainerTypesSpec FlambdaSemanticsSpec FlambdaNominalSpec
  FlambdaStaticNamesSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeRenameSpec FlambdaTypeRenameProofs FlambdaTypeRelabelSpec
  FlambdaTypeRelabelCreatorsSpec.
Import ListNotations.

(* ======================================================================== *)
(* An immutable block and a boxed number                                    *)
(* ======================================================================== *)

Theorem relabel_type_immutable_block : relabel_type_immutable_block_statement.
Proof.
  intros r is_unique tag shape alloc_mode fields.
  unfold immutable_block. rewrite length_map. reflexivity.
Qed.

Theorem relabel_type_box_number : relabel_type_box_number_statement.
Proof. intros r k contents alloc_mode. reflexivity. Qed.

(* ======================================================================== *)
(* A closure of a set of closures                                           *)
(* ======================================================================== *)

Theorem relabel_type_of_closure : relabel_type_of_closure_statement.
Proof.
  intros r slot function_types closure_types value_slot_types alloc_mode.
  unfold exactly_this_closure, at_least_this_closure.
  rewrite !domain_map_values. split; reflexivity.
Qed.
