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

(* The following attribution account is retained, byte for byte, from
   FlambdaPrimitiveSpec.v as it was before the split that moved the
   statements of its laws here. In that account, 'this file' means that
   FlambdaPrimitiveSpec.v, and 'the header above' the header of
   middle_end/flambda2/terms/flambda_primitive.ml, which is the same
   bytes as the header of this file. Of the definitions that it names,
   these are now in this file, moved with their comments unchanged: the
   tables of kinds ([arg_kind_of_unary_primitive],
   [result_kind_of_unary_primitive], [args_kind_of_binary_primitive],
   [result_kind_of_binary_primitive], [args_kind_of_variadic_primitive],
   [result_kind_of_variadic_primitive], [prim_result_kind],
   [result_kind_of_heap_primitive] and [result_kind_of_region_primitive]);
   so are the section on numbers in range and the statements of the
   laws, which it counts as the model's own. Every other definition that
   it names is still in FlambdaPrimitiveSpec.v. *)

(* This file is a partial translation into Rocq of parts of three files of
   the compiler: the definitions named here are written after those parts,
   and the rest of the file is not a translation of any file.
   After middle_end/flambda2/terms/flambda_primitive.ml: the tables of
   kinds [arg_kind_of_unary_primitive], [result_kind_of_unary_primitive],
   [args_kind_of_binary_primitive], [result_kind_of_binary_primitive],
   [args_kind_of_variadic_primitive] and
   [result_kind_of_variadic_primitive], each the table of the function of
   that name there on the primitives that the model has, the cases grouped
   otherwise, and [prim_result_kind] (result_kind' there);
   [byte_width_of_string_accessor_width], the function of that name there
   without the widths that the model has not; [array_element_ok], the
   first two cases of Array_kind.element_kinds there, made a test of a
   value; and, at the end of [eval_string_load], the cases that give the
   kind of the result of a load of each width, which are those of
   result_kind_of_binary_primitive there.
   After middle_end/flambda2/to_cmm/to_cmm_primitive.ml: the case analysis
   of [eval_unary_int_arith], by the operation and then by the kind as in
   unary_int_arith_primitive there; what each case computes is the
   model's.
   After middle_end/flambda2/simplify/simplify_unary_primitive.ml: the
   case [Boolean_not] of [eval_unary_primitive], which is the test on zero
   and on one of simplify_boolean_not there; and the two cases of
   [eval_reinterpret_64_bit_word] with what the first computes, twice the
   integer plus one, as a function convert there computes it (the two
   cases are also those of to_cmm_primitive.ml).
   The rest is not a translation. What the primitives compute ([eval_prim]
   and what it is made of, but for the parts above) is the model's own
   statement, on mathematical integers and on the values of the model; its
   comments name the functions of the compiler against which it is to be
   reviewed. [result_kind_of_heap_primitive] and
   [result_kind_of_region_primitive] are tables of the model, with no
   function of their own in the compiler; their kinds agree with those
   that flambda_primitive.ml gives the primitives that their constructors
   stand for. The section on numbers in range, the statements of the laws
   and the comments, but for the notices at the head of the file, are the
   model's own too.

   The header above is that of
   middle_end/flambda2/terms/flambda_primitive.ml,
   the first of the files of the compiler of which this file transcribes
   parts. The others:
   - middle_end/flambda2/to_cmm/to_cmm_primitive.ml,
     whose header differs from the one above; its lines of authors and
     of copyright:
(*                        Guillaume Bury, OCamlPro                        *)
(*   Copyright 2019--2019 OCamlPro SAS                                    *)
   - middle_end/flambda2/simplify/simplify_unary_primitive.ml,
     whose header differs from the one above; its lines of authors and
     of copyright:
(*                       Pierre Chambart, OCamlPro                        *)
(*           Mark Shinwell and Leo White, Jane Street Europe              *)
(*   Copyright 2013--2019 OCamlPro SAS                                    *)
(*   Copyright 2014--2019 Jane Street Group LLC                           *)
   *)

(* The laws of the primitives: what [eval_prim] (FlambdaPrimitiveSpec.v)
   is shown to do, with the definitions that the laws are stated with.
   In this order:
   - arrays: what the primitives of arrays do to the elements of an
     array, and to arrays related element by element;
   - numbers in range: which integers are those of the compiler's types,
     for a 64-bit target ([prim_in_range], [value_in_range] and what they
     are made of);
   - kinds: the kinds of the arguments and of the result of each
     primitive (the tables after flambda_primitive.ml, with
     [result_kind_of_heap_primitive] and [result_kind_of_region_primitive]),
     and [prim_args_well_kinded];
   - the equality of primitives ([prim_eq_dec], [prim_eqb]);
   - the laws of the primitives, each under the premises that the
     statement names: that a primitive computes the same under two
     static environments ([eval_prim_static_values_statement]), and has
     the same value under a second one
     ([eval_prim_statics_extend_statement]); that no symbol among its
     arguments is bound to nothing ([eval_prim_symbols_bound_statement]);
     that its arguments are of its kinds and its value of its kind
     ([eval_prim_kinds_statement]); that a property of values holds of
     its value ([eval_prim_preserves_statement]); that its value is in
     range ([eval_prim_in_range_statement]); what physical equality
     answers, where it answers, of a value and itself (that they are the
     same) and of two symbols (that they differ)
     ([phys_equal_same_statement], [phys_equal_symbols_statement]); and
     that where it has a value on the first arguments it has, on the
     second, a value related to it, one way
     ([eval_prim_related_statement]).
   The proofs are in FlambdaPrimitiveLawsProofs.v. README.md of this
   folder, section "FlambdaPrimitiveSpec.v", has the account of the
   primitives. Next: FlambdaHeapLawsSpec.v. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlOption OxCamlList.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaMapSpec
  FlambdaValueSpec.
From OxCamlFlambda2 Require Import FlambdaPrimitiveSpec.
Import ListNotations.
Local Open Scope Z_scope.

(* ======================================================================== *)
(* Arrays: the statements                                                   *)
(* ======================================================================== *)

(* What follows is what FlambdaHeapSpec.v needs of these functions. *)

(* An element that an array holds is of kind [Value]. *)
Definition array_element_kind_statement : Prop :=
  ∀ (kind : array_kind) (v : value),
    array_element_ok kind v = true -> kind_of_value v = Value.

(* The elements of an array made are its arguments, and each is one
   that the kind holds. *)
Definition array_made_of_arguments_statement : Prop :=
  ∀ (kind : array_kind) (vs elements : list value),
    array_made kind vs = Some elements ->
    elements = vs ∧ (∀ v : value, v ∈ vs -> array_element_ok kind v = true).

(* The length is that of the list: it is the same for two arrays of as
   many elements. *)
Definition array_length_of_same_length_statement : Prop :=
  ∀ elements elements' : list value,
    length elements' = length elements ->
    array_length_of elements' = array_length_of elements.

(* What a load answers is an element of the array, and one that its
   load kind takes. *)
Definition array_loaded_element_statement : Prop :=
  ∀ (load_kind : array_load_kind) (elements : list value) (index v : value),
    array_loaded load_kind elements index = Some v ->
    v ∈ elements
    ∧ array_element_ok (array_kind_of_load_kind load_kind) v = true.

(* A store keeps the number of elements; the new value is one that the
   kind of the array holds; and each element after the store is the new
   value or an element before it. So an array whose elements are values
   that its kind holds stays one. *)
Definition array_stored_elements_statement : Prop :=
  ∀ (set_kind : array_set_kind) (kind : array_kind) (elements : list value)
    (index new : value) (stored : list value),
    array_stored set_kind kind elements index new = Some stored ->
    length stored = length elements
    ∧ array_element_ok kind new = true
    ∧ (∀ v : value, v ∈ stored -> v = new ∨ v ∈ elements).

(* A load at the index of a store answers the value stored, if it is
   one that the load kind takes. *)
Definition array_load_after_store_statement : Prop :=
  ∀ (set_kind : array_set_kind) (kind : array_kind)
    (load_kind : array_load_kind) (elements : list value)
    (index new : value) (stored : list value),
    array_stored set_kind kind elements index new = Some stored ->
    array_loaded load_kind stored index
    = if array_element_ok (array_kind_of_load_kind load_kind) new
      then Some new
      else None.

(* A load at another index answers what it did before the store. *)
Definition array_load_after_other_store_statement : Prop :=
  ∀ (set_kind : array_set_kind) (kind : array_kind)
    (load_kind : array_load_kind) (elements : list value)
    (index new other : value) (stored : list value) (i j : Z),
    array_stored set_kind kind elements index new = Some stored ->
    int_of_value Standard_tagged_immediate index = Some i ->
    int_of_value Standard_tagged_immediate other = Some j ->
    i <> j ->
    array_loaded load_kind stored other
    = array_loaded load_kind elements other.

(* What the functions compute on some elements they compute on related
   ones, for a relation between values under which the second of two
   related values is of the kind of the first, and is every integer
   that the first is. A relation that [relates_constants]
   (the section "The laws of every primitive") is one, and so is the
   relation of FlambdaHeapMachineSpec.v between the values of two
   runs, which relates a poison to any value of its kind. As for
   [eval_prim_related_statement], the statements go one way. *)
Definition relates_numbers (R : value -> value -> Prop) : Prop :=
  ∀ v v' : value,
    R v v' ->
    kind_of_value v' = kind_of_value v
    ∧ (∀ (kind : standard_int) (i : Z),
        int_of_value kind v = Some i -> int_of_value kind v' = Some i).

Definition array_made_related_statement : Prop :=
  ∀ (R : value -> value -> Prop) (kind : array_kind)
    (vs vs' elements : list value),
    relates_numbers R ->
    Forall2 R vs vs' ->
    array_made kind vs = Some elements ->
    ∃ elements' : list value,
      array_made kind vs' = Some elements' ∧ Forall2 R elements elements'.

Definition array_loaded_related_statement : Prop :=
  ∀ (R : value -> value -> Prop) (load_kind : array_load_kind)
    (elements elements' : list value) (index index' v : value),
    relates_numbers R ->
    Forall2 R elements elements' ->
    R index index' ->
    array_loaded load_kind elements index = Some v ->
    ∃ v' : value,
      array_loaded load_kind elements' index' = Some v' ∧ R v v'.

Definition array_stored_related_statement : Prop :=
  ∀ (R : value -> value -> Prop) (set_kind : array_set_kind)
    (kind : array_kind) (elements elements' : list value)
    (index index' new new' : value) (stored : list value),
    relates_numbers R ->
    Forall2 R elements elements' ->
    R index index' ->
    R new new' ->
    array_stored set_kind kind elements index new = Some stored ->
    ∃ stored' : list value,
      array_stored set_kind kind elements' index' new' = Some stored'
      ∧ Forall2 R stored stored'.

(* ======================================================================== *)
(* Numbers in range                                                         *)
(* ======================================================================== *)

(* The numbers of the compiler's terms are of types that hold a range
   only; here they are integers. What follows says which integers the
   compiler's are, for a 64-bit target. A term, a value or a primitive
   is in range when every number in it is. *)

(* The tag of a block of values: the compiler's [Tag.Scannable.t], at
   least 0 and below [Obj.no_scan_tag] ([Tag.Scannable.create]). *)
Definition tag_in_range (tag : Z) : bool := (0 <=? tag) && (tag <? 251).

(* A byte of a string. *)
Definition byte_in_range (byte : Z) : bool := (0 <=? byte) && (byte <? 256).

(* An integer of the target's OCaml, of 63 bits: the compiler's
   [Target_ocaml_int.t], which the fields and the sizes of blocks and
   the discriminants of a [Switch] are, as well as the immediates. *)
Definition ocaml_int_in_range (i : Z) : bool :=
  in_range (int_width Standard_tagged_immediate) i.

(* A constant is in the range of its kind. An integer is one of the
   width of its kind ([int_width]). The number of a float or of a vector
   is its bit pattern, read as an integer in two's complement as the
   integers are: of 32 bits for a float32, 64 for a float and for a
   mask, and 128, 256 and 512 for the vectors. Null and poison have no
   number.

   In the compiler a constant is in range by its type
   ([Int_ids.Const_data.t]): an immediate is a [Target_ocaml_int.t],
   which every operation extends from the sign bit of its width
   ([One_bit_fewer]); an int8 and an int16 are a [Numeric_types.Int8.t]
   and an [Int16.t], of a private type whose values are made by
   functions that wrap or fail; an int32 and an int64 are OCaml's, and
   a nativeint a [Targetint_32_64.t]; a float and a vector are their
   bit patterns, of one or several machine words. *)
Definition const_in_range (c : const) : bool :=
  match c with
  | Naked_immediate i | Tagged_immediate i => ocaml_int_in_range i
  | Naked_int8 i => in_range 8 i
  | Naked_int16 i => in_range 16 i
  | Naked_float32 i | Naked_int32 i => in_range 32 i
  | Naked_float i | Naked_int64 i | Naked_nativeint i | Naked_mask i =>
    in_range 64 i
  | Naked_vec128 bits => in_range 128 bits
  | Naked_vec256 bits => in_range 256 bits
  | Naked_vec512 bits => in_range 512 bits
  | Null | Poison _ => true
  end.

(* What is known of a tag or a size is in range. *)
Definition known_in_range (test : Z -> bool) (known : option Z) : bool :=
  match known with
  | Some z => test z
  | None => true
  end.

(* The numbers that a primitive carries are in range: the tag of the
   block that a [Make_block] makes, and the tag, the size and the field
   of a [Block_load]. The tags are the compiler's [Tag.Scannable.t], and
   the size and the field its [Target_ocaml_int.t]. A primitive that is
   added has its case here, which is [true] if it carries no number. *)
Definition unary_primitive_in_range (p : unary_primitive) : bool :=
  match p with
  | Block_load (Block_access_values tag size _) _ field =>
    known_in_range tag_in_range tag
    && known_in_range ocaml_int_in_range size
    && ocaml_int_in_range field
  | Is_int _ | Is_null | Get_tag | Array_length _ | String_length
  | Opaque_identity _ | Unary_int_arith _ _ | Num_conv _ _ | Boolean_not
  | Unbox_number _ | Box_number _ | Untag_immediate | Tag_immediate
  | Reinterpret_64_bit_word _ =>
    true
  end.

Definition binary_primitive_in_range (p : binary_primitive) : bool :=
  match p with
  | Array_load _ _ _ | String_or_bigstring_load _ | Phys_equal _
  | Int_arith _ _ | Int_shift _ _ | Int_comp _ _ =>
    true
  end.

Definition variadic_primitive_in_range (p : variadic_primitive) : bool :=
  match p with
  | Make_block (Block_kind_values tag) => tag_in_range tag
  | Make_immutable_array _ => true
  end.

(* The primitives of the heap, too, carry the numbers of the
   [Make_block] and the access that they stand for. *)
Definition access_in_range (kind : block_access_kind) (field : Z) : bool :=
  match kind with
  | Block_access_values tag size _ =>
    known_in_range tag_in_range tag
    && known_in_range ocaml_int_in_range size
    && ocaml_int_in_range field
  end.

Definition heap_primitive_in_range (p : heap_primitive) : bool :=
  match p with
  | Make_block_with_identity _ tag => tag_in_range tag
  | Block_set kind _ field => access_in_range kind field
  | Make_mutable_array _ | Array_set _ _ => true
  end.

Definition prim_in_range (p : prim) : bool :=
  match p with
  | Unary p => unary_primitive_in_range p
  | Binary p => binary_primitive_in_range p
  | Variadic p => variadic_primitive_in_range p
  | Heap p => heap_primitive_in_range p
  | Region_primitive _ => true
  end.

(* A value is in range: its constants are, and the tags of its blocks,
   all the way down the fields of blocks, the value slots of closures,
   and the value called and the arguments of a partial application. A
   symbol is: what it is bound to is not looked at here. *)
Fixpoint value_in_range (v : value) : bool :=
  match v with
  | Value_const c | Value_boxed_number c => const_in_range c
  | Value_closure _ value_slots | Value_closure_of_set _ _ value_slots =>
    forallb (fun '(_, v) => value_in_range v) value_slots
  | Value_symbol _ | Value_location _ => true
  | Value_block tag fields =>
    tag_in_range tag && forallb value_in_range fields
  | Value_immutable_array elements => forallb value_in_range elements
  | Value_partial_application callee args _ =>
    value_in_range callee && forallb value_in_range args
  end.

(* What a symbol is bound to is in range. *)
Definition allocated_in_range (allocated : statically_allocated_value)
    : bool :=
  match allocated with
  | Static_closure _ value_slots
  | Static_closure_of_set _ _ _ value_slots =>
    forallb (fun '(_, v) => value_in_range v) value_slots
  | Static_block tag fields =>
    tag_in_range tag && forallb value_in_range fields
  | Static_boxed_number contents => value_in_range contents
  | Static_string bytes => forallb byte_in_range bytes
  | Static_immutable_array elements => forallb value_in_range elements
  | Static_imported _ => true
  end.

(* ======================================================================== *)
(* Kinds                                                                    *)
(* ======================================================================== *)

Definition naked_immediate_kind : flambda_kind :=
  Naked_number Kind_naked_immediate.

(* [Flambda_primitive.arg_kind_of_unary_primitive]. *)
Definition arg_kind_of_unary_primitive (p : unary_primitive) : flambda_kind :=
  match p with
  | Block_load _ _ _ | Is_int _ | Is_null | Get_tag | Array_length _
  | String_length | Boolean_not | Unbox_number _ | Untag_immediate
  | Reinterpret_64_bit_word Tagged_int63_as_unboxed_int64 =>
    Value
  | Opaque_identity kind => kind
  | Unary_int_arith kind _ => kind_of_standard_int kind
  | Num_conv src _ => kind_of_standard_int src
  | Box_number kind => unboxed_kind kind
  | Tag_immediate => naked_immediate_kind
  | Reinterpret_64_bit_word Unboxed_int64_as_tagged_int63 =>
    Naked_number Kind_naked_int64
  end.

(* [Flambda_primitive.result_kind_of_unary_primitive']. *)
Definition result_kind_of_unary_primitive (p : unary_primitive)
    : flambda_kind :=
  match p with
  | Is_int _ | Is_null | Get_tag | String_length | Untag_immediate =>
    naked_immediate_kind
  | Opaque_identity kind => kind
  | Unary_int_arith kind _ => kind_of_standard_int kind
  | Num_conv _ dst => kind_of_standard_int dst
  | Unbox_number kind => unboxed_kind kind
  | Block_load _ _ _ | Array_length _ | Boolean_not | Box_number _
  | Tag_immediate
  | Reinterpret_64_bit_word Unboxed_int64_as_tagged_int63 =>
    Value
  | Reinterpret_64_bit_word Tagged_int63_as_unboxed_int64 =>
    Naked_number Kind_naked_int64
  end.

(* [Flambda_primitive.args_kind_of_binary_primitive]. *)
Definition args_kind_of_binary_primitive (p : binary_primitive)
    : flambda_kind * flambda_kind :=
  match p with
  | String_or_bigstring_load _ =>
    (Value, Naked_number Kind_naked_nativeint)
  | Array_load _ _ _ | Phys_equal _ => (Value, Value)
  | Int_arith kind _ | Int_comp kind _ =>
    (kind_of_standard_int kind, kind_of_standard_int kind)
  | Int_shift kind _ => (kind_of_standard_int kind, naked_immediate_kind)
  end.

(* [Flambda_primitive.result_kind_of_binary_primitive']. *)
Definition result_kind_of_binary_primitive (p : binary_primitive)
    : flambda_kind :=
  match p with
  (* [Array_load_kind.kind_of_loaded_value], which is [Value] for the
     load kinds of the model. *)
  | Array_load _ _ _ => Value
  | Int_arith kind _ | Int_shift kind _ => kind_of_standard_int kind
  | String_or_bigstring_load (Eight | Sixteen) | Phys_equal _
  | Int_comp _ _ =>
    naked_immediate_kind
  | String_or_bigstring_load Eight_signed => Naked_number Kind_naked_int8
  | String_or_bigstring_load Sixteen_signed =>
    Naked_number Kind_naked_int16
  | String_or_bigstring_load Thirty_two => Naked_number Kind_naked_int32
  | String_or_bigstring_load Sixty_four => Naked_number Kind_naked_int64
  end.

(* [Flambda_primitive.args_kind_of_variadic_primitive]: the kind that
   every argument has (the compiler's [Variadic_all_of_kind]). *)
Definition args_kind_of_variadic_primitive (p : variadic_primitive)
    : flambda_kind :=
  match p with
  | Make_block _ | Make_immutable_array _ => Value
  end.

(* [Flambda_primitive.result_kind_of_variadic_primitive']. *)
Definition result_kind_of_variadic_primitive (p : variadic_primitive)
    : flambda_kind :=
  match p with
  | Make_block _ | Make_immutable_array _ => Value
  end.

(* The kinds of the results of the primitives of the
   heap. *)
Definition result_kind_of_heap_primitive (p : heap_primitive)
    : flambda_kind :=
  match p with
  | Make_block_with_identity _ _ | Block_set _ _ _
  | Make_mutable_array _ | Array_set _ _ =>
    Value
  end.

(* The kinds of the results of the primitives of regions: a region for
   the two that begin one, and a value for the others (the unit value
   for the two that end one, the allocation itself for
   [Local_allocation]). *)
Definition result_kind_of_region_primitive (p : region_primitive)
    : flambda_kind :=
  match p with
  | Begin_region | Begin_try_region => Region
  | End_region | End_try_region | Local_allocation => Value
  end.

(* [Flambda_primitive.result_kind']: the kind of the variable that a
   [Let] binds to the primitive. *)
Definition prim_result_kind (p : prim) : flambda_kind :=
  match p with
  | Unary p => result_kind_of_unary_primitive p
  | Binary p => result_kind_of_binary_primitive p
  | Variadic p => result_kind_of_variadic_primitive p
  | Heap p => result_kind_of_heap_primitive p
  | Region_primitive p => result_kind_of_region_primitive p
  end.

(* Whether arguments of these kinds are as many as the primitive takes,
   and of the kinds it takes. *)
Definition prim_args_well_kinded (p : prim) (kinds : list flambda_kind)
    : bool :=
  match p, kinds with
  | Unary p, [kind] => kind_eqb kind (arg_kind_of_unary_primitive p)
  | Binary p, [kind1; kind2] =>
    kind_eqb kind1 (fst (args_kind_of_binary_primitive p))
    && kind_eqb kind2 (snd (args_kind_of_binary_primitive p))
  | Variadic p, kinds =>
    forallb (fun kind => kind_eqb kind (args_kind_of_variadic_primitive p))
      kinds
  | _, _ => false
  end.

(* ======================================================================== *)
(* Equality, and which primitives to fold                                   *)
(* ======================================================================== *)

Definition prim_eq_dec : ∀ p p' : prim, {p = p'} + {p <> p'}.
Proof. repeat decide equality. Defined.

(* [Flambda_primitive.Without_args.equal]. *)
Definition prim_eqb (p p' : prim) : bool :=
  if prim_eq_dec p p' then true else false.

(* ======================================================================== *)
(* The laws of every primitive                                              *)
(* ======================================================================== *)

(* The value of a primitive depends on the static environment only
   through what the symbols among its arguments are bound to. In
   particular it does not depend on the code, and on constants it does
   not depend on the static environment at all. *)
Definition eval_prim_static_values_statement : Prop :=
  ∀ (statics statics' : static_env) (p : prim) (vs : list value),
    (∀ s : symbol,
      Value_symbol s ∈ vs ->
      lookup s (static_values statics) = lookup s (static_values statics')) ->
    eval_prim statics p vs = eval_prim statics' p vs.

(* A primitive that has a value keeps it when the static environment
   grows: when each symbol among its arguments that is bound stays bound
   to the same thing, whatever else comes to be bound. The statement
   above does not give this, as it asks of a symbol that is not bound
   that it stay so. It holds because no primitive has a value by a
   symbol's being bound to nothing
   ([eval_prim_symbols_bound_statement]). The premise is that of
   [FlambdaWellFormedSpec.statics_extend], which a run of the machine
   keeps, asked of the symbols among the arguments only. *)
Definition eval_prim_statics_extend_statement : Prop :=
  ∀ (statics statics' : static_env) (p : prim) (vs : list value)
    (v : value),
    (∀ (s : symbol) (allocated : statically_allocated_value),
      Value_symbol s ∈ vs ->
      lookup s (static_values statics) = Some allocated ->
      lookup s (static_values statics') = Some allocated) ->
    eval_prim statics p vs = Some v ->
    eval_prim statics' p vs = Some v.

(* A primitive has no value on a symbol that is bound to nothing: any
   operation on such a symbol is undefined. (The symbols that are in
   the fields of an argument are not looked at: the primitive does not
   operate on them. In a well-formed unit there is no such symbol
   anywhere.) *)
Definition eval_prim_symbols_bound_statement : Prop :=
  ∀ (statics : static_env) (p : prim) (vs : list value) (v : value)
    (s : symbol),
    eval_prim statics p vs = Some v ->
    Value_symbol s ∈ vs ->
    lookup s (static_values statics) <> None.

(* A primitive that has a value was given arguments of its kinds, as many
   as it takes, and its value is of its result kind. *)
Definition eval_prim_kinds_statement : Prop :=
  ∀ (statics : static_env) (p : prim) (vs : list value) (v : value),
    eval_prim statics p vs = Some v ->
    prim_args_well_kinded p (map kind_of_value vs) = true
    ∧ kind_of_value v = prim_result_kind p.

(* A primitive makes its value out of its arguments: it returns a number,
   one of its arguments, a block or an immutable array of them, a field
   of a block that is one of them, or an element of an immutable array
   that is one of them. So a property of values that holds of numbers,
   that holds of a block exactly when it holds of its fields and of an
   immutable array exactly when it holds of its elements
   ([holds_of_arrays]), and that holds of the fields of the static
   block, and of the elements of the static array, that a symbol with
   the property is bound to, holds of the value of a primitive whose
   arguments have it. That no
   primitive brings in a symbol or a code id is a case
   (FlambdaUnusedStaticsProofs.eval_prim_avoids). *)
Definition holds_of_numbers (P : value -> Prop) : Prop :=
  ∀ c : const, P (Value_const c) ∧ P (Value_boxed_number c).

Definition holds_of_blocks (P : value -> Prop) : Prop :=
  ∀ (tag : Z) (fields : list value),
    P (Value_block tag fields) <-> (∀ v : value, v ∈ fields -> P v).

Definition holds_of_arrays (P : value -> Prop) : Prop :=
  ∀ elements : list value,
    P (Value_immutable_array elements)
    <-> (∀ v : value, v ∈ elements -> P v).

Definition holds_in_static_blocks (statics : static_env)
    (P : value -> Prop) : Prop :=
  ∀ (s : symbol) (tag : Z) (fields : list value),
    P (Value_symbol s) ->
    lookup s (static_values statics) = Some (Static_block tag fields) ->
    ∀ v : value, v ∈ fields -> P v.

Definition holds_in_static_arrays (statics : static_env)
    (P : value -> Prop) : Prop :=
  ∀ (s : symbol) (elements : list value),
    P (Value_symbol s) ->
    lookup s (static_values statics)
    = Some (Static_immutable_array elements) ->
    ∀ v : value, v ∈ elements -> P v.

Definition eval_prim_preserves_statement : Prop :=
  ∀ (P : value -> Prop) (statics : static_env) (p : prim) (vs : list value)
    (v : value),
    holds_of_numbers P ->
    holds_of_blocks P ->
    holds_of_arrays P ->
    holds_in_static_blocks statics P ->
    holds_in_static_arrays statics P ->
    (∀ arg : value, arg ∈ vs -> P arg) ->
    eval_prim statics p vs = Some v ->
    P v.

(* A primitive brings no number out of range. One whose own numbers are
   in range ([prim_in_range]), applied to values in range, has a value
   in range, where each symbol among its arguments is bound to
   something in range. The statement above does not give this: being
   in range does not hold of every number, and holds of a block by its
   tag as well as by its fields. So the constants that the arithmetic
   makes are in the range of their kind, and the tag that [Get_tag]
   reads is an immediate. *)
Definition eval_prim_in_range_statement : Prop :=
  ∀ (statics : static_env) (p : prim) (vs : list value) (v : value),
    prim_in_range p = true ->
    (∀ (s : symbol) (allocated : statically_allocated_value),
      Value_symbol s ∈ vs ->
      lookup s (static_values statics) = Some allocated ->
      allocated_in_range allocated = true) ->
    (∀ arg : value, arg ∈ vs -> value_in_range arg = true) ->
    eval_prim statics p vs = Some v ->
    value_in_range v = true.

(* A constant of an integer kind that is in range is an integer of that
   kind: among values in range, the arithmetic, the comparisons, tagging
   and untagging have no value only on what is not a constant of their
   kind. *)
Definition int_of_value_in_range_statement : Prop :=
  ∀ (kind : standard_int) (i : Z),
    const_in_range (const_of_int kind i) = true ->
    int_of_value kind (Value_const (const_of_int kind i)) = Some i.

(* [Phys_equal] of a value against itself: where it has an answer, the
   answer is that the two are the same. Simplify folds the comparison
   of two arguments that are one constant, one symbol or one variable
   to that answer (types/provers.ml, [prove_physical_equality], its
   last match). Here there is an answer on a tagged immediate and on
   an identity only. So a term in which the comparison is folded
   refines the term that has it: it is defined wherever that one is,
   with the same answer. The converse fails, as the folded term is
   defined where the comparison has no answer, and the fold is no
   equivalence. *)
Definition phys_equal_same_statement : Prop :=
  ∀ (statics : static_env) (op : equality_comparison)
    (v result : value),
    eval_binary_primitive statics (Phys_equal op) v v = Some result ->
    result
    = naked_bool
        match op with
        | Phys_eq => true
        | Phys_neq => false
        end.

(* [Phys_equal] of two different symbols: where it has an answer, the
   answer is that the two differ. Simplify folds the comparison of two
   symbols that are not the same to that answer (types/provers.ml,
   [prove_physical_equality], its last match). Here there is an answer
   only where one of the two is an identity
   (FlambdaValueSpec.identity_of: an imported symbol of the class of
   exceptions), and the other is an identity, an allocated value or an
   import that is data. So, as for a value against itself, a term in
   which the comparison is folded refines the term that has it, and
   the fold is no equivalence. *)
Definition phys_equal_symbols_statement : Prop :=
  ∀ (statics : static_env) (op : equality_comparison) (s1 s2 : symbol)
    (result : value),
    s1 <> s2 ->
    eval_binary_primitive statics (Phys_equal op) (Value_symbol s1)
      (Value_symbol s2)
    = Some result ->
    result
    = naked_bool
        match op with
        | Phys_eq => false
        | Phys_neq => true
        end.

(* What a primitive computes on its arguments it computes on values
   that the observations read alike. The premise is a relation between
   values, the first read under [statics] and the second under
   [statics'], in three parts:
   - related values are the same constant, or neither is a constant
     ([relates_constants]);
   - a constant and a boxed number are related to themselves, and blocks
     made alike of related fields, and immutable arrays of related
     elements, are related ([relates_made]): what a primitive makes of
     related arguments is related;
   - what an observation answers of the first value it answers of the
     second, with related parts; if the first is a closure or a partial
     application so is the second; if the first is not a symbol bound
     to nothing nor is the second; if the first is an imported symbol
     the second is the same imported symbol, of the same class; and if
     the first is an immutable array so is the second, with related
     elements ([relates_observations]).
   Equality is such a relation when the two static environments are the
   same. So is the relation between a value and the same value with a
   symbol in place of some of the blocks, boxed numbers and closures in
   it, each symbol bound to what it stands for
   (FlambdaLiftSpec.value_lifted): that is what lets a [Let] of a block
   be made a static binding of a symbol.

   The law goes one way: where the primitive has a value on the first
   arguments it has a related one on the second. Nothing is said where
   it has none on the first; the second may then have a value. So it is
   not that related values cannot be told apart, only that an answer
   given of the first is given of the second.

   It holds because every primitive reads an allocated argument through
   the observations only: by its tag, its fields, its contents, and
   never by which allocation it is. It constrains what a primitive may
   ever do: none may have a value that depends on the identity of an
   immutable allocated value. In particular [Phys_equal] can have no
   value on two of them, or it would tell a block from a symbol bound to
   an equal block. What it answers of an imported symbol does depend on
   its class, and of an identity on which symbol it is, and the part of
   the premise on imported symbols is for that.
   With a heap the premise needs one more part, that a location is
   related to a location only. *)
Definition relates_constants (R : value -> value -> Prop) : Prop :=
  (∀ (c : const) (v' : value), R (Value_const c) v' -> v' = Value_const c)
  ∧ (∀ (v : value) (c : const), R v (Value_const c) -> v = Value_const c).

Definition relates_made (R : value -> value -> Prop) : Prop :=
  (∀ c : const,
    R (Value_const c) (Value_const c)
    ∧ R (Value_boxed_number c) (Value_boxed_number c))
  ∧ (∀ (tag : Z) (fields fields' : list value),
      Forall2 R fields fields' ->
      R (Value_block tag fields) (Value_block tag fields'))
  ∧ (∀ elements elements' : list value,
      Forall2 R elements elements' ->
      R (Value_immutable_array elements)
        (Value_immutable_array elements')).

Definition relates_observations (R : value -> value -> Prop)
    (statics statics' : static_env) : Prop :=
  ∀ v v' : value,
    R v v' ->
    (∀ (tag : Z) (fields : list value),
      block_of statics v = Some (tag, fields) ->
      ∃ fields' : list value,
        block_of statics' v' = Some (tag, fields') ∧ Forall2 R fields fields')
    ∧ (∀ c : const,
        boxed_number_of statics v = Some c ->
        boxed_number_of statics' v' = Some c)
    ∧ (∀ bytes : list Z,
        string_of statics v = Some bytes ->
        string_of statics' v' = Some bytes)
    ∧ (closure_of statics v <> None -> closure_of statics' v' <> None)
    ∧ (partial_application_of v <> None ->
       partial_application_of v' <> None)
    ∧ (bound_if_symbol statics v = true ->
       bound_if_symbol statics' v' = true)
    ∧ (∀ i : symbol * import_class,
        imported_of statics v = Some i ->
        imported_of statics' v' = Some i)
    ∧ (∀ elements : list value,
        array_of statics v = Some elements ->
        ∃ elements' : list value,
          array_of statics' v' = Some elements'
          ∧ Forall2 R elements elements').

Definition respects_observations (R : value -> value -> Prop)
    (statics statics' : static_env) : Prop :=
  relates_constants R ∧ relates_made R
  ∧ relates_observations R statics statics'.

Definition eval_prim_related_statement : Prop :=
  ∀ (R : value -> value -> Prop) (statics statics' : static_env) (p : prim)
    (vs vs' : list value) (v : value),
    respects_observations R statics statics' ->
    Forall2 R vs vs' ->
    eval_prim statics p vs = Some v ->
    ∃ v' : value, eval_prim statics' p vs' = Some v' ∧ R v v'.
