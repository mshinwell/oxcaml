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


(* Four functions that make a type, under a renaming of symbols and
   code ids.

   FlambdaTypeRelabelSpec.v has the action of a renaming of symbols and
   code ids (FlambdaStaticNamesSpec.static_renaming) on a type
   ([relabel_type]). This file states that the action goes inside the
   type of an immutable block, inside the type of a boxed number and
   inside the two types of a closure of a set of closures.

   What is stated, in this order, each with no premise.
   - The type of the immutable blocks of a tag with fields of given
     types ([immutable_block]), relabelled, is the type of the
     immutable blocks of that tag with fields of the given types
     relabelled; the uniqueness, the tag, the shape and the allocation
     mode are kept.
   - The type of a boxed number with contents of a given type
     ([box_number]), relabelled, is the type of a boxed number with
     contents of the given type relabelled; the kind of number and the
     allocation mode are kept.
   - For each of [exactly_this_closure] and [at_least_this_closure]:
     the type that the function makes from a function slot, a map of
     function types, a map of closure types, a map of value slot types
     and an allocation mode, relabelled, is the type that the function
     makes from the same function slot, the three maps relabelled and
     the same allocation mode. In the map of function types a function
     type that is known has its code id relabelled
     ([relabel_function_type]) and an entry that is unknown stays
     unknown; in the two other maps each type is relabelled. Each map
     keeps its keys.
   The proofs are in FlambdaTypeRelabelCreatorsProofs.v. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaMapSpec FlambdaSemanticsSpec FlambdaNominalSpec
  FlambdaStaticNamesSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeRenameSpec FlambdaTypeRelabelSpec.
Import ListNotations.

(* ======================================================================== *)
(* An immutable block and a boxed number                                    *)
(* ======================================================================== *)

(* The type of the immutable blocks of a tag with fields of given
   types, relabelled, is the type of the immutable blocks of that tag
   with fields of the given types relabelled, with the same
   uniqueness, shape and allocation mode. *)
Definition relabel_type_immutable_block_statement : Prop :=
  ∀ (r : static_renaming) (is_unique : bool) (tag : Z) (shape : block_shape)
    (alloc_mode : Alloc_mode.t) (fields : list flambda_type),
    relabel_type r (immutable_block is_unique tag shape alloc_mode fields)
    = immutable_block is_unique tag shape alloc_mode
        (map (relabel_type r) fields).

(* The type of a boxed number with contents of a given type,
   relabelled, is the type of a boxed number of the same kind with
   contents of the given type relabelled, with the same allocation
   mode. *)
Definition relabel_type_box_number_statement : Prop :=
  ∀ (r : static_renaming) (k : boxable_number) (contents : flambda_type)
    (alloc_mode : Alloc_mode.t),
    relabel_type r (box_number k contents alloc_mode)
    = box_number k (relabel_type r contents) alloc_mode.

(* ======================================================================== *)
(* A closure of a set of closures                                           *)
(* ======================================================================== *)

(* For each of [exactly_this_closure] and [at_least_this_closure]: the
   type that the function makes from a function slot, a map of
   function types, a map of closure types, a map of value slot types
   and an allocation mode, relabelled, is the type that the function
   makes from the same function slot, the three maps relabelled and
   the same allocation mode. In the map of function types a function
   type that is known has its code id relabelled and an entry that is
   unknown stays unknown; in the two other maps each type is
   relabelled. Each map keeps its keys. *)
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
