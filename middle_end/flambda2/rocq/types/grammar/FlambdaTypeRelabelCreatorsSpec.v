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


(* Four functions for building types commute with renaming symbols and code ids.

   A renaming of symbols and code ids ([static_renaming],
   FlambdaStaticNamesSpec.v) acts on a type by [relabel_type]
   (FlambdaTypeRelabelSpec.v). The statements say that the action goes
   inside the types that [immutable_block], [box_number],
   [exactly_this_closure] and [at_least_this_closure] make
   (FlambdaTypeGrammar.v): relabelling the type made is the same as making
   it from the relabelled arguments. A known function type has its code id
   relabelled ([relabel_function_type]); tags, slots, shapes, kinds,
   uniqueness and allocation modes are kept. The statements have no
   premise. The proofs are in FlambdaTypeRelabelCreatorsProofs.v. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaContainerTypesSpec FlambdaSemanticsSpec FlambdaNominalSpec
  FlambdaStaticNamesSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeRenameSpec FlambdaTypeRelabelSpec.
Import ListNotations.

(* ======================================================================== *)
(* An immutable block and a boxed number                                    *)
(* ======================================================================== *)

(* Relabelling the type of the immutable blocks of a tag relabels the
   types of the fields. *)
Definition relabel_type_immutable_block_statement : Prop :=
  ∀ (r : static_renaming) (is_unique : bool) (tag : Z) (shape : block_shape)
    (alloc_mode : Alloc_mode.t) (fields : list flambda_type),
    relabel_type r (immutable_block is_unique tag shape alloc_mode fields)
    = immutable_block is_unique tag shape alloc_mode
        (map (relabel_type r) fields).

(* Relabelling the type of a boxed number relabels the type of its
   contents. *)
Definition relabel_type_box_number_statement : Prop :=
  ∀ (r : static_renaming) (k : boxable_number) (contents : flambda_type)
    (alloc_mode : Alloc_mode.t),
    relabel_type r (box_number k contents alloc_mode)
    = box_number k (relabel_type r contents) alloc_mode.

(* ======================================================================== *)
(* A closure of a set of closures                                           *)
(* ======================================================================== *)

(* For [exactly_this_closure] and [at_least_this_closure], relabelling the
   type of a closure relabels the function types, the closure types and the
   value slot types given; an unknown function type stays unknown. *)
Definition relabel_type_of_closure_statement : Prop :=
  ∀ (r : static_renaming) (slot : function_slot)
    (function_types : finite_map (Or_unknown.t function_type))
    (closure_types value_slot_types : finite_map flambda_type)
    (alloc_mode : Alloc_mode.t),
    relabel_type r
      (exactly_this_closure slot function_types closure_types
         value_slot_types alloc_mode)
    = exactly_this_closure slot
        (map_values (or_unknown_map (relabel_function_type r)) function_types)
        (map_values (relabel_type r) closure_types)
        (map_values (relabel_type r) value_slot_types) alloc_mode
    ∧ relabel_type r
        (at_least_this_closure slot function_types closure_types
           value_slot_types alloc_mode)
      = at_least_this_closure slot
          (map_values (or_unknown_map (relabel_function_type r))
             function_types)
          (map_values (relabel_type r) closure_types)
          (map_values (relabel_type r) value_slot_types) alloc_mode.
