(**************************************************************************)
(*                                                                        *)
(*                                 OCaml                                  *)
(*                                                                        *)
(*             Xavier Leroy, projet Cristal, INRIA Rocquencourt           *)
(*            Mark Shinwell and Xavier Clerc, Jane Street Europe          *)
(*                                                                        *)
(*   Copyright 1996 Institut National de Recherche en Informatique et     *)
(*     en Automatique.                                                    *)
(*                                                                        *)
(*   Copyright 2017--2019 Jane Street Group LLC                           *)
(*                                                                        *)
(*   All rights reserved.  This file is distributed under the terms of    *)
(*   the GNU Lesser General Public License version 2.1, with the          *)
(*   special exception on linking described in the file LICENSE.          *)
(*                                                                        *)
(**************************************************************************)

(* This file is a partial translation into Rocq of two files of the
   compiler. Its inductive types, but [heap_primitive] and
   [region_primitive], are written after type declarations of those files,
   cut down: a type has only the constructors that the model has, and a
   constructor only the arguments that the model has, some under another
   name. The comment on each names the declaration, and the head comment
   below lists the differences.
   After middle_end/flambda2/terms/flambda_primitive.mli: [signedness]
   (signed_or_unsigned there), [block_access_field_kind],
   [block_access_kind], [unary_int_arith_op], [reinterpret_64_bit_word],
   [array_kind], [array_kind_for_length], [array_load_kind],
   [unary_primitive], [binary_int_arith_op], [int_shift_op],
   [int_comparison] (comparison there), [int_comparison_behaviour]
   (comparison_behaviour there), [string_accessor_width],
   [equality_comparison], [binary_primitive], [block_kind],
   [variadic_primitive], [init_or_assign] and [array_set_kind]; three of
   the constructors of [prim] (Without_args.t there); and the constructors
   of [heap_primitive] and of [region_primitive] other than
   [Local_allocation], which stand for constructors of the unary, binary,
   ternary and variadic primitives of that file, as the comment on each
   says, two of them under names of the model.
   After middle_end/flambda2/terms/mutability.mli: [mutability], and
   [cell_mutability], which is two of its three cases under names of the
   model.
   The rest is not a translation: the choice of the fragment; the gathering
   of the primitives of the heap and of regions into the types
   [heap_primitive] and [region_primitive], with the constructors [Heap],
   [Region_primitive] and [Local_allocation]; and the comments, but for the
   notices at the head of the file.

   The header above is that of
   middle_end/flambda2/terms/flambda_primitive.mli,
   the first of the files of the compiler of which this file transcribes
   parts. The others:
   - middle_end/flambda2/terms/mutability.mli,
     whose header differs from the one above; its lines of authors and
     of copyright:
(*                       Pierre Chambart, OCamlPro                        *)
(*           Mark Shinwell and Leo White, Jane Street Europe              *)
(*   Copyright 2013--2020 OCamlPro SAS                                    *)
(*   Copyright 2014--2020 Jane Street Group LLC                           *)
   *)

(* The head comment that the account above names is this one: it lists the
   differences in short, and README.md of this folder, section
   "FlambdaPrimitiveModel.v", lists them in full.

   The primitives of Flambda 2 as the semantics sees them: a fragment,
   with the compiler's names. The file holds definitions only: the types
   of the primitives without their arguments, after
   middle_end/flambda2/terms/flambda_primitive.mli and
   middle_end/flambda2/terms/mutability.mli. In this order:
   - what the arguments of a primitive are made of: [signedness], the
     kinds of a block access, [Mutability.t], the unary operations on
     integers, [Reinterpret_64_bit_word.t] and the kinds of arrays;
   - [unary_primitive]; the operations, comparisons and widths that the
     binary primitives take, and [binary_primitive]; [Block_kind.t] and
     [variadic_primitive];
   - the primitives of the heap ([heap_primitive]: blocks and arrays
     that have an identity), with what they take ([cell_mutability],
     [Init_or_assign.t], [Array_set_kind.t]);
   - the primitives of regions ([region_primitive]);
   - last, [prim], the compiler's [Without_args.t]: one constructor each
     for the unary, the binary and the variadic primitives, those of the
     heap and those of regions.
   Every other primitive is left out. The conversion from the compiler's
   terms must refuse a primitive that is not here, and a primitive whose
   fields have a value that is not here; it must never approximate one.

   README.md of this folder, section "FlambdaPrimitiveModel.v", lists
   the primitives of the fragment and the differences from the compiler,
   and says how to add a primitive. The differences, in short: no
   allocation modes ([Local_allocation] after an allocation says that it
   is local); [Make_block] and [Make_array] are split by mutability,
   those that make a value with an identity going under [Heap]; blocks
   and arrays are of values only; the comparisons are of integers only;
   strings only, no bytes or bigstrings; [Num_conv] and
   [Reinterpret_64_bit_word] between integers only; no [middle_end_only]
   on [Opaque_identity]; a number has no range in its type; and some
   constructors are prefixed ([Int_], [Phys_], [Array_], [Load_],
   [Set_]) or renamed ([Unary_int_arith], [Make_immutable_array]).

   Next: what each primitive computes is semantics/FlambdaPrimitiveSpec.v,
   and what those of the heap do, semantics/FlambdaHeapSpec.v; the terms that
   apply a primitive are FlambdaModel.v. *)

From Stdlib Require Import ZArith.
From OxCamlFlambda2 Require Import FlambdaKindModel.

(* [Flambda_primitive.signed_or_unsigned]. *)
Inductive signedness : Type :=
  | Signed
  | Unsigned.

(* [Flambda_primitive.Block_access_field_kind.t]. *)
Inductive block_access_field_kind : Type :=
  | Any_value
  | Immediate.

(* [Flambda_primitive.Block_access_kind.t]. *)
Inductive block_access_kind : Type :=
  | Block_access_values (tag : option Z) (size : option Z)
      (field_kind : block_access_field_kind).

(* [Mutability.t]. *)
Inductive mutability : Type :=
  | Mutable
  | Immutable
  | Immutable_unique.

(* [Flambda_primitive.unary_int_arith_op]. *)
Inductive unary_int_arith_op : Type :=
  | Not
  | Swap_byte_endianness.

(* [Flambda_primitive.Reinterpret_64_bit_word.t], between integers. *)
Inductive reinterpret_64_bit_word : Type :=
  | Tagged_int63_as_unboxed_int64
  | Unboxed_int64_as_tagged_int63.

(* [Flambda_primitive.Array_kind.t], of the arrays whose elements are of
   kind [Value]. *)
Inductive array_kind : Type :=
  | Array_immediates
  | Array_gc_ignorable_values
  | Array_values.

(* [Flambda_primitive.Array_kind_for_length.t]. *)
Inductive array_kind_for_length : Type :=
  | Array_kind (kind : array_kind)
  | Float_array_opt_dynamic.

(* [Flambda_primitive.Array_load_kind.t], of the same arrays. *)
Inductive array_load_kind : Type :=
  | Load_immediates
  | Load_gc_ignorable_values
  | Load_values.

(* [Flambda_primitive.unary_primitive]. *)
Inductive unary_primitive : Type :=
  | Block_load (kind : block_access_kind) (mut : mutability) (field : Z)
  | Is_int (variant_only : bool)
  | Is_null
  | Get_tag
  | Array_length (kind : array_kind_for_length)
  | String_length
  | Opaque_identity (kind : flambda_kind)
  | Unary_int_arith (kind : standard_int) (op : unary_int_arith_op)
  | Num_conv (src dst : standard_int)
  | Boolean_not
  | Unbox_number (kind : boxable_number)
  | Box_number (kind : boxable_number)
  | Untag_immediate
  | Tag_immediate
  | Reinterpret_64_bit_word (reinterpret : reinterpret_64_bit_word).

(* [Flambda_primitive.binary_int_arith_op]. *)
Inductive binary_int_arith_op : Type :=
  | Add
  | Sub
  | Mul
  | Div (s : signedness)
  | Mod (s : signedness)
  | And
  | Or
  | Xor.

(* [Flambda_primitive.int_shift_op]. *)
Inductive int_shift_op : Type :=
  | Lsl
  | Lsr
  | Asr.

(* [Flambda_primitive.comparison], of integers. *)
Inductive int_comparison : Type :=
  | Int_eq
  | Int_neq
  | Int_lt (s : signedness)
  | Int_gt (s : signedness)
  | Int_le (s : signedness)
  | Int_ge (s : signedness).

(* [Flambda_primitive.comparison_behaviour], of integers. *)
Inductive int_comparison_behaviour : Type :=
  | Yielding_bool (c : int_comparison)
  | Yielding_int_like_compare_functions (s : signedness).

(* [Flambda_primitive.string_accessor_width], of the integers. *)
Inductive string_accessor_width : Type :=
  | Eight
  | Eight_signed
  | Sixteen
  | Sixteen_signed
  | Thirty_two
  | Sixty_four.

(* [Flambda_primitive.equality_comparison]. *)
Inductive equality_comparison : Type :=
  | Phys_eq
  | Phys_neq.

(* [Flambda_primitive.binary_primitive]. *)
Inductive binary_primitive : Type :=
  | Array_load (kind : array_kind) (load_kind : array_load_kind)
      (mut : mutability)
  | String_or_bigstring_load (width : string_accessor_width)
  | Phys_equal (op : equality_comparison)
  | Int_arith (kind : standard_int) (op : binary_int_arith_op)
  | Int_shift (kind : standard_int) (op : int_shift_op)
  | Int_comp (kind : standard_int) (behaviour : int_comparison_behaviour).

(* [Flambda_primitive.Block_kind.t]. *)
Inductive block_kind : Type :=
  | Block_kind_values (tag : Z).

(* [Flambda_primitive.variadic_primitive]. *)
Inductive variadic_primitive : Type :=
  | Make_block (kind : block_kind)
  | Make_immutable_array (kind : array_kind).

(* The primitives of the heap that are not above, under one constructor
   of [prim]. They came with the prototype of the heap, which changed
   no constructor that existed, and they stayed here when the machine
   came to run them (FlambdaSemanticsStepSpec.step, by
   FlambdaHeapSpec.exec_prim). The compiler has them elsewhere: its
   [Make_block] has a [Mutability.t], and its [Block_set] is a binary
   primitive. The load from a block that has an identity is [Block_load]
   above, with its mutability, and the comparison of two such blocks is
   [Phys_equal] above: FlambdaHeapSpec.v says what they do on a
   location. The two primitives of arrays that are here are with them
   for the same reason: the compiler's [Make_array] is a variadic
   primitive with its [Mutability.t], and its [Array_set] a ternary one.
   The length and the load of an array are [Array_length] and
   [Array_load] above. *)

(* [Mutability.t] without [Immutable]: the mutability of a block that
   has an identity. *)
Inductive cell_mutability : Type :=
  | Cell_mutable
  | Cell_immutable_unique.

(* [Flambda_primitive.Init_or_assign.t], without the mode of an
   assignment. *)
Inductive init_or_assign : Type :=
  | Initialization
  | Assignment.

(* [Flambda_primitive.Array_set_kind.t], of the arrays whose elements are
   of kind [Value]. *)
Inductive array_set_kind : Type :=
  | Set_immediates
  | Set_gc_ignorable_values
  | Set_values (init : init_or_assign).

Inductive heap_primitive : Type :=
  (* [Make_block (Values (tag, _), Mutable | Immutable_unique, _)]:
     variadic. The allocation mode is not here: a [Local_allocation]
     after it says that the allocation is local (below). *)
  | Make_block_with_identity (mut : cell_mutability) (tag : Z)
  (* [Block_set { kind; init; field }]: binary. *)
  | Block_set (kind : block_access_kind) (init : init_or_assign) (field : Z)
  (* [Make_array (kind, Mutable, _)]: variadic. The allocation mode is
     not here either. *)
  | Make_mutable_array (kind : array_kind)
  (* [Array_set (kind, set_kind)]: ternary. *)
  | Array_set (kind : array_kind) (set_kind : array_set_kind).

(* The primitives of regions, under one constructor of [prim]. The
   machine of FlambdaSemanticsSpec.v gives none of them a value: a term
   that has one is for the machine of FlambdaRegionsSpec.v, which says
   what each does, and the conversion of the test tool makes them for
   the run on that machine only.

   [Begin_region] and [Begin_try_region] are the compiler's variadic
   primitives of those names with [ghost = false], and take no
   argument: the parent region that the compiler's may be given is not
   here, as nothing runs for it. [End_region] and [End_try_region] are
   the compiler's unary primitives with [ghost = false], on the
   variable of the region. The compiler's four with [ghost = true] are
   not here: nothing runs for them either.

   [Local_allocation] is no primitive of the compiler. The allocation
   primitives and the sets of closures of the model have no allocation
   mode, so the mode [Local] of an allocation is said by a second
   [Let], put directly after that of the allocation:
   [Local_allocation] applied to the variable of the allocation, and
   then to the variable of the region that the mode names, if the
   conversion has one for it (it has none for the region of the code
   that the allocation is in, for which nothing is passed when the
   program runs). The conversion has the second [Let] bind the same
   variable again. *)
Inductive region_primitive : Type :=
  | Begin_region
  | Begin_try_region
  | End_region
  | End_try_region
  | Local_allocation.

(* [Flambda_primitive.Without_args.t]: a primitive without its
   arguments. *)
Inductive prim : Type :=
  | Unary (p : unary_primitive)
  | Binary (p : binary_primitive)
  | Variadic (p : variadic_primitive)
  | Heap (p : heap_primitive)
  | Region_primitive (p : region_primitive).
