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



(* Where the prover of a field of an immutable block answers a simple.

   [Provers.meet_block_field_simple] (FlambdaProvers.v) is the prover
   that Simplify asks when it simplifies the load of a field of an
   immutable block ([simplify_immutable_block_load0],
   simplify/simplify_unary_primitive.ml). It is given a typing
   environment, a least name mode, the kind expected of the field, the
   type of the block and the index of the field. Where it answers
   [Known_result] of a simple, Simplify puts the simple in the place
   of the load.

   Where the type of the field is an alias of a simple [c], the simple
   answered is the one that [Typing_env.get_canonical_simple_exn]
   answers for [c] at the least name mode given, with no name mode
   given for [c].

   - [meet_block_field_simple_known_statement]: the conditions on the
     expansion of the type of the block ([expand_head],
     FlambdaExpandHead.v) and on the lookup of the field
     ([row_like_for_blocks_get_field], FlambdaTypeAccessSpec.v) under
     which the prover answers [Known_result].
   - [meet_block_field_simple_of_immutable_block_statement]: the first
     statement for a type that expands as the type that
     [immutable_block] (FlambdaTypeGrammar.v) makes from a list of
     types of fields.
   The proofs are in FlambdaProversBlockFieldProofs.v. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaMapSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeAccessSpec FlambdaBindingTime FlambdaTypingEnv
  FlambdaExpandHead FlambdaProvers.
Import ListNotations.

(* ======================================================================== *)
(* Where the prover answers a simple                                        *)
(* ======================================================================== *)

(* [expand_head] answers, for [t], an expanded type whose description
   is a head of values. The part of that head that is not null is a
   variant with a known row of blocks; the head may allow null or not.
   The lookup of the field at [field_index] in the row answers the
   type [ty], so the row is not bottom. The kind of [ty] is
   [field_kind]. [ty] is an alias of the simple [c], and
   [Typing_env.get_canonical_simple_exn], asked for [c] at the least
   name mode [min_name_mode] with no name mode given for [c], answers
   [s]. Then the prover answers [Known_result s]. *)
Definition meet_block_field_simple_known_statement : Prop :=
  ∀ (tenv : Typing_env.t) (min_name_mode : Name_mode.t)
    (field_kind : flambda_kind) (t : flambda_type) (field_index : nat)
    (e : Expanded_type.t) (is_int get_tag : option variable)
    (immediates : Or_unknown.t flambda_type) (blocks : row_like_for_blocks)
    (extensions : variant_extensions) (is_unique : bool) (null : is_null)
    (ty : flambda_type) (c s : simple),
    expand_head tenv t = Some e ->
    Expanded_type.descr e
    = Ok
        (Expanded_type.Head_value
           (Head_of_kind_value
              (Ok
                 (Variant is_int immediates get_tag (Or_unknown.Known blocks)
                    extensions is_unique))
              null)) ->
    row_like_for_blocks_get_field blocks field_index = Ok ty ->
    kind ty = field_kind ->
    get_alias_opt ty = Some c ->
    Typing_env.get_canonical_simple_exn tenv (Some min_name_mode) None c
    = Some (Some s) ->
    Provers.meet_block_field_simple tenv min_name_mode field_kind t
      field_index
    = Some (Meet_shortcut.Known_result s).

(* ======================================================================== *)
(* At a type that expands as the type of an immutable block                 *)
(* ======================================================================== *)

(* The statement above for a type [t] that has the expansion of
   [immutable_block is_unique tag shape alloc_mode fields]. The type
   [t] need not be that type: [expand_head] answers the same for an
   alias whose canonical element at the least name mode [In_types] has
   that type in the environment. The type at [field_index] of [fields]
   is [ty]. The kind of [ty] is [field_kind]. [ty] is an alias of the
   simple [c], and [Typing_env.get_canonical_simple_exn], asked for
   [c] at the least name mode [min_name_mode] with no name mode given
   for [c], answers [s]. Then the prover answers [Known_result s]. *)
Definition meet_block_field_simple_of_immutable_block_statement : Prop :=
  ∀ (tenv : Typing_env.t) (min_name_mode : Name_mode.t)
    (field_kind : flambda_kind) (t : flambda_type) (field_index : nat)
    (is_unique : bool) (tag : Z) (shape : block_shape)
    (alloc_mode : Alloc_mode.t) (fields : list flambda_type)
    (ty : flambda_type) (c s : simple),
    expand_head tenv t
    = Expanded_type.of_non_alias_type
        (immutable_block is_unique tag shape alloc_mode fields) ->
    nth_error fields field_index = Some ty ->
    kind ty = field_kind ->
    get_alias_opt ty = Some c ->
    Typing_env.get_canonical_simple_exn tenv (Some min_name_mode) None c
    = Some (Some s) ->
    Provers.meet_block_field_simple tenv min_name_mode field_kind t
      field_index
    = Some (Meet_shortcut.Known_result s).
