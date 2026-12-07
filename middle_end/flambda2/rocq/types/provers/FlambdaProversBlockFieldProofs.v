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


(* Proofs of the statements of FlambdaProversBlockFieldSpec.v. Nothing
   here needs review.

   The prover is unfolded and each test of its text is rewritten with the
   premise that decides it. The statement on the type of an immutable
   block follows from the general one: that type is not an alias, its
   expansion is computed, and the one tag of its blocks gives the type
   of the field at the index. Blocks that give a type for a field are
   not bottom, which is the first test of the prover. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaContainerTypesSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeAccessSpec FlambdaBindingTime FlambdaTypingEnv
  FlambdaExpandHead FlambdaProvers FlambdaProversBlockFieldSpec.
Import ListNotations.

(* The test of equality of kinds holds of a kind and itself. *)
Lemma kind_eqb_same (k : flambda_kind) : kind_eqb k k = true.
Proof.
  unfold kind_eqb. destruct (kind_eq_dec k k) as [ _ | Hne ];
    [ reflexivity | contradiction Hne; reflexivity ].
Qed.

(* Blocks that give a type for a field are not bottom. *)
Lemma get_field_known_not_bottom (blocks : row_like_for_blocks)
    (field_index : nat) (ty : flambda_type) :
  row_like_for_blocks_get_field blocks field_index = Ok ty ->
  row_like_for_blocks_is_bottom blocks = false.
Proof.
  intros Hfield.
  destruct blocks as [known_tags other_tags alloc_mode].
  destruct known_tags as [ | binding known_tags ]; [ | reflexivity ].
  destruct other_tags as [ case | ]; [ reflexivity | ].
  simpl in Hfield. discriminate Hfield.
Qed.

Theorem meet_block_field_simple_known :
  meet_block_field_simple_known_statement.
Proof.
  intros tenv min_name_mode field_kind t field_index e is_int get_tag
    immediates blocks extensions is_unique null ty c s Hexpand Hdescr
    Hfield Hkind Halias Hcanonical.
  unfold Provers.meet_block_field_simple, Provers.gen_value_to_meet,
    Provers.expand_head.
  rewrite Hexpand. cbv beta iota.
  unfold descr_oub_of_expanded. rewrite Hdescr. cbv beta iota.
  unfold Provers.meet_block_field_simple_value.
  rewrite (get_field_known_not_bottom blocks field_index ty Hfield),
    Hfield, Hkind, kind_eqb_same.
  cbv beta iota. cbn [negb].
  unfold Provers.canonical_simple_of_alias.
  rewrite Halias, Hcanonical. reflexivity.
Qed.

(* The blocks of one tag and of one known size are their own singleton. *)
Lemma get_singleton_create_exactly (tag : Z) (size : nat)
    (shape : block_shape) (maps_to : list flambda_type)
    (alloc_mode : Alloc_mode.t) :
  row_like_for_blocks_get_singleton
    (row_like_for_blocks_create_exactly tag size shape maps_to alloc_mode)
  = Some (tag, shape, size, maps_to, alloc_mode).
Proof.
  unfold row_like_for_blocks_get_singleton,
    row_like_for_blocks_create_exactly.
  cbn -[Z.eqb].
  unfold Keyed.get_singleton_binding, Keyed.compact, Keyed.tabulate,
    Keyed.domain.
  simpl.
  rewrite Z.eqb_refl. reflexivity.
Qed.

(* The blocks of the type of an immutable block give the type at the
   index of its list of types of fields. *)
Lemma get_field_create_exactly (tag : Z) (shape : block_shape)
    (fields : list flambda_type) (alloc_mode : Alloc_mode.t)
    (field_index : nat) (ty : flambda_type) :
  nth_error fields field_index = Some ty ->
  row_like_for_blocks_get_field
    (row_like_for_blocks_create_exactly tag (length fields) shape fields
       alloc_mode)
    field_index
  = Ok ty.
Proof.
  intros Hnth.
  unfold row_like_for_blocks_get_field.
  rewrite get_singleton_create_exactly.
  assert (Hbelow : field_index < length fields).
  { apply nth_error_Some. rewrite Hnth. discriminate. }
  apply Nat.leb_gt in Hbelow. rewrite Hbelow, Hnth. reflexivity.
Qed.

Theorem meet_block_field_simple_of_immutable_block :
  meet_block_field_simple_of_immutable_block_statement.
Proof.
  intros tenv min_name_mode field_kind t field_index is_unique tag shape
    alloc_mode fields ty c s Hexpand Hnth Hkind Halias Hcanonical.
  set (blocks :=
         row_like_for_blocks_create_exactly tag (length fields) shape fields
           alloc_mode).
  apply meet_block_field_simple_known with
    (e :=
       Expanded_type.create_value
         (Head_of_kind_value
            (Ok
               (Variant None
                  (Or_unknown.Known
                     (bottom (Naked_number Kind_naked_immediate)))
                  None (Or_unknown.Known blocks) No_extensions is_unique))
            Not_null))
    (is_int := None) (get_tag := None)
    (immediates :=
       Or_unknown.Known (bottom (Naked_number Kind_naked_immediate)))
    (blocks := blocks) (extensions := No_extensions)
    (is_unique := is_unique) (null := Not_null) (ty := ty) (c := c);
    [ rewrite Hexpand; reflexivity | reflexivity
    | exact (get_field_create_exactly tag shape fields alloc_mode
               field_index ty Hnth)
    | exact Hkind | exact Halias | exact Hcanonical ].
Qed.
