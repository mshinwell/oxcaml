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


(* When a Flambda type is well formed.

   This file is to be reviewed: the table below against the compiler,
   [type_well_formed] and the tests defined with it against the table,
   and the statements. The grammar of types (FlambdaTypeGrammar.v) is that
   of the compiler's private types, so it admits types that the compiler
   never builds; meet, join, the provers and reification rely on a type
   being as the creation functions make it. The boolean test
   [type_well_formed] states what they rely on, as the part for types of
   the model's well-formedness (FlambdaWellFormedSpec.v has the part for
   terms). It is meant to hold of every type that the compiler builds.

   The table gives the conditions, and how the compiler, run with no option
   that adds checks, establishes each.
   1. Sets of numbers in a head, and the set of strings of a [String], are
      not empty. The type of the compiler's sets of numbers ensures it
      (type_grammar.mli: "Invariant: the float/integer sets ... are
      non-empty"), and [Head_of_kind_naked_immediate] gives bottom or stops
      on an empty set.
   2. There is no type [Type_naked_number Kind_naked_immediate]: the
      compiler's [Naked_immediate] is [Type_naked_immediate] here.
   3. The type [immediates] of a variant is of kind naked immediate, as
      [Type_grammar.create_variant] and [tag_immediate] check.
   4. The contents of a boxed number are of the naked number kind that it
      boxes, as [Type_grammar.box_float] and the eight like it check.
   5. A closure type of an entry of closures is of kind value, as
      [Product.Function_slot_indexed.create] checks.
   6. The product of a case of blocks has as many types as the size of its
      index if the size is exact, and no more if it is a lower bound.
      [Row_like_for_blocks.create] and the like build it so.
   7. A mixed record has a non-empty flat suffix ([block_shape_canonical]),
      as [Scannable_block_shape.from_mixed_block_shape] ensures.
   8. In a case of closures, (a) every slot to which the entry gives a type
      is in the index, (b) an exact index has the function slot of the
      case, and (c) an exact index has a function type, possibly unknown,
      for each of its closures. [More_type_creators] builds (a) for
      function types and value slots, [exactly_this_closure] builds (c),
      and [Row_like_for_closures.get_single_tag] stops on a single case
      that breaks (b).
   9. A map binds a key once. The compiler's maps do so by their type; the
      model's maps are lists in which the first binding of a key wins
      (FlambdaContainerTypesSpec.v).
   10. Every type inside a well-formed type is well formed.

   Where the compiler does not establish a condition, the model is
   stricter (decision D32, discrepancies T1-5 and T1-7), and a CR-someday
   marks the place.

   The statements describe the tests of the structures that hold maps,
   say when the creation functions give well-formed types, and state what
   conditions 6, 7 and 8 give. The proofs are in
   FlambdaTypeWellFormedProofs.v, which needs no review. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaContainerTypesSpec
  FlambdaValueSpec FlambdaSemanticsSpec.
From OxCamlFlambda2 Require FlambdaClosuresSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec.
Import ListNotations.

(* ======================================================================== *)
(* The conditions on one structure                                          *)
(* ======================================================================== *)

(* Condition 1: a set, as the list of its elements, is not empty. *)
Definition non_empty {A : Type} (l : list A) : bool :=
  match l with
  | [] => false
  | _ :: _ => true
  end.

(* Condition 9: the keys of a map, in the order of its bindings. A map
   binds a key once when they are distinct ([Keyed.distinct]). *)
Definition keys {K A : Type} (bindings : Keyed.finite_map K A) : list K :=
  map fst bindings.

(* Condition 2: a kind of naked numbers whose types are made with
   [Type_naked_number]. *)
Definition has_naked_number_types (k : naked_number_kind) : bool :=
  match k with
  | Kind_naked_immediate => false
  | _ => true
  end.

(* Condition 7: [block_shape_canonical], as a test. *)
(* CR-someday mshinwell: [block_shape_canonical_b] is stricter than the
   compiler, in which a mixed shape with an empty flat suffix can be made,
   by [Mixed_block_shape.from_prefix_size_and_suffix_elements], which only
   the parser of fexpr calls. Theorems that assume [type_well_formed] leave
   out a type that breaks it (D32). *)
Definition block_shape_canonical_b (shape : block_shape) : bool :=
  match shape with
  | Scannable (Mixed_record _ flat_suffix) => non_empty flat_suffix
  | Scannable Value_only | Float_record => true
  end.

Definition block_shape_canonical_b_iff_statement : Prop :=
  ∀ shape : block_shape,
    block_shape_canonical_b shape = true <-> block_shape_canonical shape.

(* A type that is unknown, bottom or an alias is well formed; one given
   by a head is if the head is. *)
Definition descr_well_formed {head : Type} (head_well_formed : head -> bool)
    (ty : type_descr head) : bool :=
  match ty with
  | Ok (No_alias head) => head_well_formed head
  | Unknown | Bottom | Ok (Equals _) => true
  end.

(* Condition 1, for naked immediates. *)
Definition head_of_kind_naked_immediate_well_formed
    (head : head_of_kind_naked_immediate) : bool :=
  match naked_immediates head with
  | Or_unknown.Known numbers => non_empty numbers
  | Or_unknown.Unknown => true
  end.

(* Condition 6: the product of a case of blocks against the size of its
   index. *)
(* CR-someday mshinwell: [block_product_fits] is stricter than the
   compiler, whose [Row_like_for_blocks.create_raw], with which meet and
   join build, checks nothing. Theorems that assume [type_well_formed]
   leave out a type that breaks it (D32). *)
Definition block_product_fits (index : row_like_index nat block_shape)
    (maps_to : list flambda_type) : bool :=
  match index_domain index with
  | Row_like_index_domain.Known size => Nat.eqb (length maps_to) size
  | Row_like_index_domain.At_least size => Nat.leb (length maps_to) size
  end.

(* Conditions 6 and 7 for a case of blocks, with the tests of its types
   and of its extension, for which the two function arguments stand: they
   are defined below. In a branch that never runs, an immutable block can
   have field types whose kinds disagree with its shape:
   [simplify_make_block] (Simplify_variadic_primitive.v) uses the argument
   types. *)
Definition block_case_well_formed (type_well_formed : flambda_type -> bool)
    (env_extension_well_formed : env_extension -> bool)
    (case : row_like_block_case) : bool :=
  block_product_fits (case_index case) (case_maps_to case)
  && block_shape_canonical_b (index_shape (case_index case))
  && every_b type_well_formed (case_maps_to case)
  && env_extension_well_formed (case_env_extension case).

(* Condition 8b: an exact index has the function slot of its case. *)
(* CR-someday mshinwell: [closures_index_has_slot] rejects an exact index
   that lacks the function slot of its case in every case. The compiler
   rejects it only in [Row_like_for_closures.get_single_tag], for a single
   case, and not where the type is made. Theorems that assume
   [type_well_formed] leave out such a type (D32). *)
Definition closures_index_has_slot (slot : function_slot)
    (index : row_like_index set_of_closures_contents unit) : bool :=
  match index_domain index with
  | Row_like_index_domain.Known contents =>
    among slot (contents_closures contents)
  | Row_like_index_domain.At_least _ => true
  end.

(* Conditions 8a and 8c: the slots to which an entry gives function
   types, closure types and value slot types, against the index of its
   case. *)
(* CR-someday mshinwell: [closures_entry_slots_fit] asks 8a and 8c of every
   entry, which the compiler checks nowhere:
   [Row_like_for_closures.create_raw] gives neither, and
   [exactly_this_closure] and [at_least_this_closure] leave the closure
   types to their caller.
   Theorems that assume [type_well_formed] leave out such a type (D32). *)
Definition closures_entry_slots_fit
    (index : row_like_index set_of_closures_contents unit)
    (function_slots closure_slots : list function_slot)
    (value_slots : list value_slot) : bool :=
  all_among function_slots
    (contents_closures (closures_index_contents index))
  && all_among closure_slots
       (contents_closures (closures_index_contents index))
  && all_among value_slots
       (contents_value_slots (closures_index_contents index))
  && match index_domain index with
     | Row_like_index_domain.Known contents =>
       all_among (contents_closures contents) function_slots
     | Row_like_index_domain.At_least _ => true
     end.

(* ======================================================================== *)
(* A well-formed type                                                       *)
(* ======================================================================== *)

(* [type_well_formed] and the six tests defined with it, one for each
   structure of the grammar; the number of a condition is beside the line
   that asks it. The cases of a map are tested only at the bindings that
   count ([Keyed.for_all_bindings_b]). *)
Fixpoint type_well_formed (t : flambda_type) {struct t} : bool :=
  match t with
  | Type_value ty => descr_well_formed head_of_kind_value_well_formed ty
  | Type_naked_immediate ty =>
    descr_well_formed head_of_kind_naked_immediate_well_formed ty (* 1 *)
  | Type_naked_number k ty =>
    has_naked_number_types k (* 2 *)
    && descr_well_formed non_empty ty (* 1 *)
  | Type_rec_info _ | Type_region _ => true
  end

with head_of_kind_value_well_formed (head : head_of_kind_value)
    {struct head} : bool :=
  match head with
  | Head_of_kind_value non_null _ =>
    match non_null with
    | Ok head => head_of_kind_value_non_null_well_formed head
    | Unknown | Bottom => true
    end
  end

with head_of_kind_value_non_null_well_formed
    (head : head_of_kind_value_non_null) {struct head} : bool :=
  match head with
  (* CR-someday mshinwell: Conditions 3 and 4 are stricter than the
     compiler for a head that meet or join builds: the creation functions
     of heads ([Head_of_kind_value_non_null.create_variant],
     [create_boxed_float] and the like) do not check them. Theorems that
     assume [type_well_formed] leave out a type that breaks them (D32). *)
  | Variant _ immediates _ blocks extensions _ =>
    match immediates with
    | Or_unknown.Known ty =>
      kind_eqb (kind ty) (Naked_number Kind_naked_immediate) (* 3 *)
      && type_well_formed ty
    | Or_unknown.Unknown => true
    end
    && match blocks with
       | Or_unknown.Known blocks => row_like_for_blocks_well_formed blocks
       | Or_unknown.Unknown => true
       end
    && match extensions with
       | No_extensions => true
       | Ext when_immediate when_block =>
         env_extension_well_formed when_immediate
         && env_extension_well_formed when_block
       end
  | Mutable_block _ => true
  | Boxed_number k contents _ =>
    kind_eqb (kind contents) (unboxed_kind k) (* 4 *)
    && type_well_formed contents
  | Closures by_function_slot _ =>
    row_like_for_closures_well_formed by_function_slot
  (* CR-someday mshinwell: The strings of a [String]: nothing in the
     compiler checks that their set is not empty
     ([Head_of_kind_value_non_null.create_string]). Theorems that assume
     [type_well_formed] leave out a type that breaks this (D32). *)
  | String strs => non_empty strs (* 1 *)
  end

with row_like_for_blocks_well_formed (blocks : row_like_for_blocks)
    {struct blocks} : bool :=
  match blocks with
  | Row_like_for_blocks known_tags other_tags _ =>
    Keyed.distinct Z.eqb (keys known_tags) (* 9 *)
    && Keyed.for_all_bindings_b Z.eqb
         (fun _ case =>
            match case with
            | Or_unknown.Known case =>
              block_case_well_formed type_well_formed
                env_extension_well_formed case (* 6, 7 *)
            | Or_unknown.Unknown => true
            end)
         known_tags
    && match other_tags with
       | Or_bottom.Ok case =>
         block_case_well_formed type_well_formed env_extension_well_formed
           case (* 6, 7 *)
       | Or_bottom.Bottom => true
       end
  end

with row_like_for_closures_well_formed (closures : row_like_for_closures)
    {struct closures} : bool :=
  match closures with
  | Row_like_for_closures known_closures =>
    distinct (keys known_closures) (* 9 *)
    && for_all_bindings_b
         (fun slot case =>
            closures_index_has_slot slot (case_index case) (* 8b *)
            && closures_entry_well_formed (case_index case)
                 (case_maps_to case)
            && env_extension_well_formed (case_env_extension case))
         known_closures
  end

(* An entry of closures, under the index of its case. *)
with closures_entry_well_formed
    (index : row_like_index set_of_closures_contents unit)
    (entry : closures_entry) {struct entry} : bool :=
  match entry with
  | Closures_entry function_types closure_types value_slot_types =>
    closures_entry_slots_fit index (domain function_types)
      (domain closure_types) (domain value_slot_types) (* 8a, 8c *)
    && distinct (keys function_types) (* 9 *)
    && distinct (keys closure_types) (* 9 *)
    && distinct (keys value_slot_types) (* 9 *)
    && for_all_bindings_b
         (fun _ ty => kind_eqb (kind ty) Value (* 5 *) && type_well_formed ty)
         closure_types
    && for_all_bindings_b (fun _ ty => type_well_formed ty) value_slot_types
  end

with env_extension_well_formed (extension : env_extension)
    {struct extension} : bool :=
  match extension with
  | Env_extension equations =>
    Keyed.distinct name_eqb (keys equations) (* 9 *)
    && Keyed.for_all_bindings_b name_eqb (fun _ ty => type_well_formed ty)
         equations
  end.

(* A case of blocks, and a case of closures at a function slot. *)
Definition row_like_block_case_well_formed (case : row_like_block_case)
    : bool :=
  block_case_well_formed type_well_formed env_extension_well_formed case.

Definition row_like_closures_case_well_formed (slot : function_slot)
    (case : row_like_closures_case) : bool :=
  closures_index_has_slot slot (case_index case)
  && closures_entry_well_formed (case_index case) (case_maps_to case)
  && env_extension_well_formed (case_env_extension case).

(* ======================================================================== *)
(* The structures that hold maps, by what the maps bind                     *)
(* ======================================================================== *)

Definition row_like_block_case_well_formed_iff_statement : Prop :=
  ∀ case : row_like_block_case,
    row_like_block_case_well_formed case = true
    <-> block_product_fits (case_index case) (case_maps_to case) = true
        ∧ block_shape_canonical (index_shape (case_index case))
        ∧ (∀ ty : flambda_type,
            ty ∈ case_maps_to case -> type_well_formed ty = true)
        ∧ env_extension_well_formed (case_env_extension case) = true.

Definition row_like_for_blocks_well_formed_iff_statement : Prop :=
  ∀ (known_tags : Keyed.finite_map Z (Or_unknown.t row_like_block_case))
    (other_tags : Or_bottom.t row_like_block_case)
    (alloc_mode : Alloc_mode.t),
    row_like_for_blocks_well_formed
      (Row_like_for_blocks known_tags other_tags alloc_mode)
    = true
    <-> Keyed.distinct Z.eqb (keys known_tags) = true
        ∧ (∀ (tag : Z) (case : row_like_block_case),
            Keyed.lookup Z.eqb tag known_tags
            = Some (Or_unknown.Known case) ->
            row_like_block_case_well_formed case = true)
        ∧ match other_tags with
          | Or_bottom.Ok case => row_like_block_case_well_formed case = true
          | Or_bottom.Bottom => True
          end.

Definition row_like_for_closures_well_formed_iff_statement : Prop :=
  ∀ known_closures : finite_map row_like_closures_case,
    row_like_for_closures_well_formed (Row_like_for_closures known_closures)
    = true
    <-> distinct (keys known_closures) = true
        ∧ (∀ (slot : function_slot) (case : row_like_closures_case),
            lookup slot known_closures = Some case ->
            row_like_closures_case_well_formed slot case = true).

Definition closures_entry_well_formed_iff_statement : Prop :=
  ∀ (index : row_like_index set_of_closures_contents unit)
    (function_types : finite_map (Or_unknown.t function_type))
    (closure_types value_slot_types : finite_map flambda_type),
    closures_entry_well_formed index
      (Closures_entry function_types closure_types value_slot_types)
    = true
    <-> closures_entry_slots_fit index (domain function_types)
          (domain closure_types) (domain value_slot_types)
        = true
        ∧ (distinct (keys function_types) = true
           ∧ distinct (keys closure_types) = true
           ∧ distinct (keys value_slot_types) = true)
        ∧ (∀ (g : function_slot) (ty : flambda_type),
            lookup g closure_types = Some ty ->
            kind ty = Value ∧ type_well_formed ty = true)
        ∧ (∀ (w : value_slot) (ty : flambda_type),
            lookup w value_slot_types = Some ty ->
            type_well_formed ty = true).

Definition env_extension_well_formed_iff_statement : Prop :=
  ∀ equations : Keyed.finite_map name flambda_type,
    env_extension_well_formed (Env_extension equations) = true
    <-> Keyed.distinct name_eqb (keys equations) = true
        ∧ (∀ (n : name) (ty : flambda_type),
            Keyed.lookup name_eqb n equations = Some ty ->
            type_well_formed ty = true).

(* ======================================================================== *)
(* The creation functions give well-formed types                            *)
(* ======================================================================== *)

(* The creation functions of the statements up to
   [relation_types_well_formed_statement] give a well-formed type whatever
   their arguments. *)

Definition unknown_well_formed_statement : Prop :=
  ∀ k : flambda_kind, type_well_formed (unknown k) = true.

Definition bottom_well_formed_statement : Prop :=
  ∀ k : flambda_kind, type_well_formed (bottom k) = true.

Definition alias_type_of_well_formed_statement : Prop :=
  ∀ (k : flambda_kind) (s : simple),
    type_well_formed (alias_type_of k s) = true.

Definition type_for_const_well_formed_statement : Prop :=
  ∀ c : const, type_well_formed (type_for_const c) = true.

Definition null_well_formed_statement : Prop :=
  type_well_formed null = true.

Definition any_non_null_value_well_formed_statement : Prop :=
  type_well_formed any_non_null_value = true.

Definition mutable_block_well_formed_statement : Prop :=
  ∀ alloc_mode : Alloc_mode.t,
    type_well_formed (mutable_block alloc_mode) = true.

Definition this_immutable_string_well_formed_statement : Prop :=
  ∀ bytes : list Z, type_well_formed (this_immutable_string bytes) = true.

Definition these_naked_immediates_well_formed_statement : Prop :=
  ∀ imms : list Z, type_well_formed (these_naked_immediates imms) = true.

Definition these_tagged_immediates_well_formed_statement : Prop :=
  ∀ imms : list Z, type_well_formed (these_tagged_immediates imms) = true.

Definition any_tagged_immediate_well_formed_statement : Prop :=
  type_well_formed any_tagged_immediate = true.

Definition any_block_well_formed_statement : Prop :=
  type_well_formed any_block = true.

Definition relation_types_well_formed_statement : Prop :=
  ∀ n : name,
    type_well_formed (is_int_for_scrutinee n) = true
    ∧ type_well_formed (get_tag_for_block n) = true
    ∧ type_well_formed (is_null_for_scrutinee n) = true.

(* The creation functions below give a well-formed type exactly when the
   conditions on the right of the equivalence hold. For conditions 3 and 4,
   those are what the compiler's function checks. *)

Definition create_variant_well_formed_statement : Prop :=
  ∀ (is_unique : bool) (immediates : Or_unknown.t flambda_type)
    (blocks : Or_unknown.t row_like_for_blocks)
    (extensions : variant_extensions),
    type_well_formed (create_variant is_unique immediates blocks extensions)
    = true
    <-> match immediates with
        | Or_unknown.Known ty =>
          kind ty = Naked_number Kind_naked_immediate
          ∧ type_well_formed ty = true
        | Or_unknown.Unknown => True
        end
        ∧ match blocks with
          | Or_unknown.Known blocks =>
            row_like_for_blocks_well_formed blocks = true
          | Or_unknown.Unknown => True
          end
        ∧ match extensions with
          | No_extensions => True
          | Ext when_immediate when_block =>
            env_extension_well_formed when_immediate = true
            ∧ env_extension_well_formed when_block = true
          end.

Definition tag_immediate_well_formed_statement : Prop :=
  ∀ t : flambda_type,
    type_well_formed (tag_immediate t) = true
    <-> kind t = Naked_number Kind_naked_immediate
        ∧ type_well_formed t = true.

Definition box_number_well_formed_statement : Prop :=
  ∀ (k : boxable_number) (contents : flambda_type)
    (alloc_mode : Alloc_mode.t),
    type_well_formed (box_number k contents alloc_mode) = true
    <-> kind contents = unboxed_kind k ∧ type_well_formed contents = true.

(* In the compiler the tags are a set, and the cases a map on it. *)
Definition blocks_with_these_tags_well_formed_statement : Prop :=
  ∀ (tags : list Z) (alloc_mode : Alloc_mode.t),
    type_well_formed (blocks_with_these_tags tags alloc_mode) = true
    <-> Keyed.distinct Z.eqb tags = true.

Definition create_closures_well_formed_statement : Prop :=
  ∀ (alloc_mode : Alloc_mode.t) (by_function_slot : row_like_for_closures),
    type_well_formed (create_closures alloc_mode by_function_slot) = true
    <-> row_like_for_closures_well_formed by_function_slot = true.

(* The three ways to make blocks of one case. The caller owes the size of
   the product, which the compiler's [Row_like_for_blocks.create] takes
   from the product. *)
Definition row_like_for_blocks_create_well_formed_statement : Prop :=
  ∀ (tag : Z) (size : nat) (shape : block_shape)
    (maps_to : list flambda_type) (alloc_mode : Alloc_mode.t),
    let types_well_formed :=
      block_shape_canonical shape
      ∧ ∀ ty : flambda_type, ty ∈ maps_to -> type_well_formed ty = true
    in
    (row_like_for_blocks_well_formed
       (row_like_for_blocks_create_exactly tag size shape maps_to alloc_mode)
     = true
     <-> length maps_to = size ∧ types_well_formed)
    ∧ (row_like_for_blocks_well_formed
         (row_like_for_blocks_create_at_least tag size shape maps_to
            alloc_mode)
       = true
       <-> length maps_to <= size ∧ types_well_formed)
    ∧ (row_like_for_blocks_well_formed
         (row_like_for_blocks_create_at_least_unknown_tag size shape maps_to
            alloc_mode)
       = true
       <-> length maps_to <= size ∧ types_well_formed).

Definition immutable_block_well_formed_statement : Prop :=
  ∀ (is_unique : bool) (tag : Z) (shape : block_shape)
    (alloc_mode : Alloc_mode.t) (fields : list flambda_type),
    type_well_formed (immutable_block is_unique tag shape alloc_mode fields)
    = true
    <-> block_shape_canonical shape
        ∧ (∀ ty : flambda_type, ty ∈ fields -> type_well_formed ty = true).

(* The closure at a function slot of a set known exactly, and of a set
   known to include the slots given. The conditions on the right are what
   the caller owes. *)
Definition exactly_this_closure_well_formed_statement : Prop :=
  ∀ (this_function_slot : function_slot)
    (function_types : finite_map (Or_unknown.t function_type))
    (closure_types value_slot_types : finite_map flambda_type)
    (alloc_mode : Alloc_mode.t),
    type_well_formed
      (exactly_this_closure this_function_slot function_types closure_types
         value_slot_types alloc_mode)
    = true
    <-> is_bound this_function_slot function_types = true
        ∧ all_among (domain closure_types) (domain function_types) = true
        ∧ (distinct (keys function_types) = true
           ∧ distinct (keys closure_types) = true
           ∧ distinct (keys value_slot_types) = true)
        ∧ (∀ (g : function_slot) (ty : flambda_type),
            lookup g closure_types = Some ty ->
            kind ty = Value ∧ type_well_formed ty = true)
        ∧ (∀ (w : value_slot) (ty : flambda_type),
            lookup w value_slot_types = Some ty ->
            type_well_formed ty = true).

Definition at_least_this_closure_well_formed_statement : Prop :=
  ∀ (this_function_slot : function_slot)
    (function_types : finite_map (Or_unknown.t function_type))
    (closure_types value_slot_types : finite_map flambda_type)
    (alloc_mode : Alloc_mode.t),
    type_well_formed
      (at_least_this_closure this_function_slot function_types closure_types
         value_slot_types alloc_mode)
    = true
    <-> all_among (domain closure_types) (domain function_types) = true
        ∧ (distinct (keys function_types) = true
           ∧ distinct (keys closure_types) = true
           ∧ distinct (keys value_slot_types) = true)
        ∧ (∀ (g : function_slot) (ty : flambda_type),
            lookup g closure_types = Some ty ->
            kind ty = Value ∧ type_well_formed ty = true)
        ∧ (∀ (w : value_slot) (ty : flambda_type),
            lookup w value_slot_types = Some ty ->
            type_well_formed ty = true).

(* ======================================================================== *)
(* What the conditions give                                                 *)
(* ======================================================================== *)

(* The first four statements below apply to well-formed cases the
   statements of FlambdaTypeMeaningSpec.v on what the operations on types
   rely on. *)

(* Condition 6. A well-formed case of blocks admits no block if one of
   the types of its product has no value. *)
Definition well_formed_block_case_empty_statement : Prop :=
  ∀ (statics : static_env) (vars : env) (tag : Z) (fields : list value)
    (case : row_like_block_case) (ty : flambda_type),
    row_like_block_case_well_formed case = true ->
    ty ∈ case_maps_to case ->
    (∀ v : value, ~ type_satisfied statics vars v ty) ->
    ~ row_like_block_case_satisfied statics vars tag fields case.

(* Condition 7. Two well-formed cases of blocks that admit one block
   have the same shape. *)
Definition well_formed_block_cases_shape_statement : Prop :=
  ∀ (statics : static_env) (vars : env) (tag : Z) (fields : list value)
    (case case' : row_like_block_case),
    row_like_block_case_well_formed case = true ->
    row_like_block_case_well_formed case' = true ->
    row_like_block_case_satisfied statics vars tag fields case ->
    row_like_block_case_satisfied statics vars tag fields case' ->
    index_shape (case_index case) = index_shape (case_index case').

(* Condition 8a. In a well-formed case of closures that admits a closure,
   a function slot whose code the entry knows has that code in the set, and
   a value slot that the entry gives a type has contents of that type. *)
Definition well_formed_closures_case_function_code_statement : Prop :=
  ∀ (statics : static_env) (vars : env) (v : value) (slot : function_slot)
    (functions : list (function_slot * code_id))
    (value_slots : list (value_slot * value))
    (function_types : finite_map (Or_unknown.t function_type))
    (closure_types value_slot_types : finite_map flambda_type)
    (index : row_like_index set_of_closures_contents unit)
    (extension : env_extension) (g : function_slot)
    (function_type : function_type),
    let case :=
      Row_like_case
        (Closures_entry function_types closure_types value_slot_types) index
        extension
    in
    row_like_closures_case_well_formed slot case = true ->
    row_like_closures_case_satisfied statics vars v slot functions
      value_slots case ->
    lookup g function_types = Some (Or_unknown.Known function_type) ->
    lookup g functions = Some (function_type_code_id function_type).

Definition well_formed_closures_case_value_slot_statement : Prop :=
  ∀ (statics : static_env) (vars : env) (v : value) (slot : function_slot)
    (functions : list (function_slot * code_id))
    (value_slots : list (value_slot * value))
    (function_types : finite_map (Or_unknown.t function_type))
    (closure_types value_slot_types : finite_map flambda_type)
    (index : row_like_index set_of_closures_contents unit)
    (extension : env_extension) (w : value_slot) (ty : flambda_type),
    let case :=
      Row_like_case
        (Closures_entry function_types closure_types value_slot_types) index
        extension
    in
    row_like_closures_case_well_formed slot case = true ->
    row_like_closures_case_satisfied statics vars v slot functions
      value_slots case ->
    lookup w value_slot_types = Some ty ->
    ∃ contents : value,
      lookup w value_slots = Some contents
      ∧ type_satisfied statics vars contents ty.

(* Condition 8a, for closure types: in a well-formed case that admits a
   closure, a slot with a closure type projects to a closure of that type.
   It assumes a valid static environment: an invalid one may name no
   symbol for the slot that the projection from a symbol reads. *)
Definition well_formed_closures_case_closure_type_statement : Prop :=
  ∀ (statics : static_env) (vars : env) (v : value) (slot : function_slot)
    (functions : list (function_slot * code_id))
    (value_slots : list (value_slot * value))
    (function_types : finite_map (Or_unknown.t function_type))
    (closure_types value_slot_types : finite_map flambda_type)
    (index : row_like_index set_of_closures_contents unit)
    (extension : env_extension) (g : function_slot) (ty : flambda_type),
    let case :=
      Row_like_case
        (Closures_entry function_types closure_types value_slot_types) index
        extension
    in
    FlambdaClosuresSpec.statics_valid statics ->
    closure_in_set statics v = Some (slot, functions, value_slots) ->
    row_like_closures_case_well_formed slot case = true ->
    row_like_closures_case_satisfied statics vars v slot functions
      value_slots case ->
    lookup g closure_types = Some ty ->
    ∃ closure : value,
      project_function_slot statics slot g v = Some closure
      ∧ type_satisfied statics vars closure ty.

(* Condition 8c. In a well-formed case of closures whose index is
   exact, the function at the slot of the case has a function type. *)
Definition well_formed_exact_case_function_type_statement : Prop :=
  ∀ (slot : function_slot)
    (function_types : finite_map (Or_unknown.t function_type))
    (closure_types value_slot_types : finite_map flambda_type)
    (contents : set_of_closures_contents) (extension : env_extension),
    row_like_closures_case_well_formed slot
      (Row_like_case
         (Closures_entry function_types closure_types value_slot_types)
         (Row_like_index (Row_like_index_domain.Known contents) tt)
         extension)
    = true ->
    is_bound slot function_types = true.
