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

   Simplify asks [Provers.meet_block_field_simple] (FlambdaProvers.v) when
   it simplifies the load of a field of an immutable block
   ([simplify_immutable_block_load0], simplify/simplify_unary_primitive.ml),
   and where the prover answers [Known_result] of a simple, Simplify puts
   the simple in the place of the load. The prover is given a typing
   environment, a least name mode, the kind expected of the field, the type
   of the block and the index of the field.

   The statements cover a lookup in a known row of blocks and a lookup in
   the field list of [immutable_block] when [t] has its expansion. In both
   cases the field type must have the expected kind and be an alias of a
   simple [c]. If [Typing_env.get_canonical_simple_exn] answers [s] for
   [c] at the given least name mode, the prover answers [Known_result s].
   The proofs are in FlambdaProversBlockFieldProofs.v. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaContainerTypesSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeAccessSpec FlambdaBindingTime FlambdaTypingEnv
  FlambdaExpandHead FlambdaProvers.
Import ListNotations.

(* ======================================================================== *)
(* Where the prover answers a simple                                        *)
(* ======================================================================== *)

(* The type [t] expands ([expand_head]) as a variant with a known row of
   blocks, null allowed or not, and the field of that row at [field_index]
   ([row_like_for_blocks_get_field], FlambdaTypeAccessSpec.v) is [ty]. *)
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

(* [t] expands as the type that [immutable_block] makes from [fields], whose
   element at [field_index] is [ty]. [t] may be an alias whose canonical
   element at [Name_mode.in_types] has that type in the environment. *)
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
