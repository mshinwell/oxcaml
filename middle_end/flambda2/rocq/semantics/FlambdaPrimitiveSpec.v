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

(* The following attribution account describes FlambdaPrimitiveSpec.v
   before this split. The tables of kinds that it names
   ([arg_kind_of_unary_primitive], [result_kind_of_unary_primitive],
   [args_kind_of_binary_primitive], [result_kind_of_binary_primitive],
   [args_kind_of_variadic_primitive], [result_kind_of_variadic_primitive],
   [prim_result_kind], [result_kind_of_heap_primitive] and
   [result_kind_of_region_primitive]), the section on numbers in range and
   the statements of the laws are now in FlambdaPrimitiveLawsSpec.v,
   moved with their comments unchanged; that file retains this account.
   Every other definition that it names is still in this file. *)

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

(* What the primitives of FlambdaPrimitiveModel.v compute.
   [eval_prim statics p vs] is the value of the primitive [p]
   applied to the values [vs], if it has one. Of a primitive that it
   computes, where it has none, the term is undefined; the primitives of
   the heap and the accesses to an array that has an identity it leaves
   to FlambdaHeapSpec.exec_prim (below). In this order:
   - integers of a width: the model is of a 64-bit target, and
     arithmetic is on mathematical integers and wraps ([wrap]);
   - integer arithmetic and comparison (after unary_int_arith_primitive of
     middle_end/flambda2/to_cmm/to_cmm_primitive.ml for the unary
     operations);
   - arrays: what the four primitives of arrays compute on the elements of
     an array, for an immutable array here and for a cell of the heap in
     FlambdaHeapSpec.v;
   - the primitives, each against what Simplify takes it to compute
     (middle_end/flambda2/simplify/simplify_unary_primitive.ml,
     simplify_binary_primitive.ml, simplify_variadic_primitive.ml), up to
     [eval_prim].
   The laws, with the definitions that they are stated with (which
   integers are those of the compiler's types, the kinds of the arguments
   and of the result of each primitive, the equality of primitives), are
   in FlambdaPrimitiveLawsSpec.v.

   A primitive has no value when it is not given as many arguments as it
   takes, when an argument is not of its kind, when an argument is not
   what the primitive is for (the cases are at each primitive), when it
   computes with an integer out of the range of its kind, and when an
   argument is a symbol that is bound to nothing. [eval_prim] has no value
   on a primitive of the heap, nor on an access to an array that has an
   identity: those are FlambdaHeapSpec.v's. The rest of the model does
   not look inside a primitive: it uses the laws, which hold of every
   primitive.

   README.md of this folder, section "FlambdaPrimitiveSpec.v", has the
   whole account. Next: FlambdaHeapSpec.v. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlOption OxCamlList.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaMapSpec
  FlambdaValueSpec.
Import ListNotations.

Local Open Scope Z_scope.

(* ======================================================================== *)
(* Integers of a width                                                      *)
(* ======================================================================== *)

(* The integers of [width] bits: the signed reading of a machine register
   of that width. *)
Definition in_range (width z : Z) : bool :=
  (- 2 ^ (width - 1) <=? z) && (z <? 2 ^ (width - 1)).

(* Two's-complement wrap-around: the integer of [width] bits that differs
   from [z] by a multiple of [2 ^ width]. *)
Definition wrap (width z : Z) : Z :=
  (z + 2 ^ (width - 1)) mod 2 ^ width - 2 ^ (width - 1).

(* The unsigned reading of an integer of [width] bits. *)
Definition unsigned (width z : Z) : Z :=
  if z <? 0 then z + 2 ^ width else z.

Definition reading (width : Z) (s : signedness) (z : Z) : Z :=
  match s with
  | Signed => z
  | Unsigned => unsigned width z
  end.

(* The number of bits of the integers of a kind, on a 64-bit target. *)
Definition int_width (kind : standard_int) : Z :=
  match kind with
  | Standard_tagged_immediate | Standard_naked_immediate => 63
  | Standard_naked_int8 => 8
  | Standard_naked_int16 => 16
  | Standard_naked_int32 => 32
  | Standard_naked_int64 | Standard_naked_nativeint => 64
  end.

(* The constant that is an integer of a kind. *)
Definition const_of_int (kind : standard_int) (i : Z) : const :=
  match kind with
  | Standard_tagged_immediate => Tagged_immediate i
  | Standard_naked_immediate => Naked_immediate i
  | Standard_naked_int8 => Naked_int8 i
  | Standard_naked_int16 => Naked_int16 i
  | Standard_naked_int32 => Naked_int32 i
  | Standard_naked_int64 => Naked_int64 i
  | Standard_naked_nativeint => Naked_nativeint i
  end.

(* The integer that a value is, if it is a constant of the kind and in
   its range. A constant that is out of the range of its kind is not an
   integer of that kind, so the arithmetic, the comparisons, tagging and
   untagging have no value on it. The compiler cannot build such a
   constant, a unit that passes FlambdaWellFormedSpec.numbers_in_range
   has none, and no primitive makes one (the section "Numbers in
   range"): so in the run of such a unit the test of the range here
   never fails ([int_of_value_in_range_statement]). *)
Definition int_of_value (kind : standard_int) (v : value) : option Z :=
  match kind, v with
  | Standard_tagged_immediate, Value_const (Tagged_immediate i)
  | Standard_naked_immediate, Value_const (Naked_immediate i)
  | Standard_naked_int8, Value_const (Naked_int8 i)
  | Standard_naked_int16, Value_const (Naked_int16 i)
  | Standard_naked_int32, Value_const (Naked_int32 i)
  | Standard_naked_int64, Value_const (Naked_int64 i)
  | Standard_naked_nativeint, Value_const (Naked_nativeint i) =>
    if in_range (int_width kind) i then Some i else None
  | _, _ => None
  end.

Definition is_tagged_immediate (v : value) : bool :=
  is_some (int_of_value Standard_tagged_immediate v).

(* ======================================================================== *)
(* Integer arithmetic and comparison                                        *)
(* ======================================================================== *)

(* [Int_arith]. Addition, subtraction and multiplication wrap. Division
   truncates towards zero and [Mod] is its remainder, with the sign of
   the dividend; the unsigned ones are those of the unsigned readings.
   Neither has a value on a zero divisor: the compiler tests for zero
   before a division, and Simplify takes one by zero to be unreachable
   ([Simplify_binary_primitive], [op_lhs_unknown]). The least integer
   divided by minus one wraps to itself. The bitwise operations are those
   of two's complement. *)
(* CR mshinwell: [Div] and [Mod] have no value on a zero divisor. It is
   what Simplify assumes, which makes such a division [Invalid]. It is
   right for a division of the source, which follows a test of the
   divisor. Nothing checks it for the unsafe divisions that the front
   end makes without a test (those of comprehensions), where the
   machine's division traps on x86-64. It would be wrong if a division
   by zero that is reached has to mean something, or if a pass may move
   a division to where its divisor has not been tested. Decision D14. *)
Definition eval_int_arith (width : Z) (op : binary_int_arith_op) (a b : Z)
    : option Z :=
  match op with
  | Add => Some (wrap width (a + b))
  | Sub => Some (wrap width (a - b))
  | Mul => Some (wrap width (a * b))
  | Div s =>
    if b =? 0 then None
    else Some (wrap width (Z.quot (reading width s a) (reading width s b)))
  | Mod s =>
    if b =? 0 then None
    else Some (wrap width (Z.rem (reading width s a) (reading width s b)))
  | And => Some (wrap width (Z.land a b))
  | Or => Some (wrap width (Z.lor a b))
  | Xor => Some (wrap width (Z.lxor a b))
  end.

(* The integer whose bytes are those of a list, the least significant
   first. Of each element of the list only the low eight bits are
   taken, which changes nothing of a byte. It is at least 0. *)
Fixpoint little_endian (bytes : list Z) : Z :=
  match bytes with
  | [] => 0
  | byte :: rest => byte mod 256 + 256 * little_endian rest
  end.

(* The low [count] bytes of an integer in two's complement, the least
   significant first. *)
Fixpoint bytes_of (count : nat) (z : Z) : list Z :=
  match count with
  | O => []
  | S count => z mod 256 :: bytes_of count (z / 256)
  end.

(* The integer, at least 0, whose [count] bytes are the low [count]
   bytes of [z] in the opposite order. *)
Definition swap_bytes (count : nat) (z : Z) : Z :=
  little_endian (rev (bytes_of count z)).

(* The unary [Int_arith].
   [Not] is the complement of every bit, which for an integer in two's
   complement is its opposite less one. The result is in range as it
   is; it is wrapped so that this is evident (FlambdaPrimitiveLawsProofs.v,
   [eval_unary_int_arith_not]).
   [Swap_byte_endianness] puts the bytes of an integer in the opposite
   order, and is not the same thing at every kind:
   - at the two kinds of immediates it is the swap of the two low bytes
     and nothing of the others: the result is from 0 to 65535, whatever
     the bits of the argument above the sixteenth. It is what [%bswap16]
     of the source becomes, which is on an [int];
   - at the naked int8 it is the integer itself (wrapped here, as for
     [Not]);
   - at the naked int16, int32, int64 and nativeint it is the integer
     of the kind whose bytes are those of the argument in the opposite
     order, so that the last byte of the argument gives the sign.
   This is [To_cmm_primitive.unary_int_arith_primitive], and what
   Simplify computes of a constant: [swap_byte_endianness] of each
   [Int_number_kind] of [Number_adjuncts], which for the immediates is
   [Target_ocaml_int.get_least_significant_16_bits_then_byte_swap]. *)
Definition eval_unary_int_arith (kind : standard_int)
    (op : unary_int_arith_op) (a : Z) : Z :=
  match op with
  | Not => wrap (int_width kind) (Z.lnot a)
  | Swap_byte_endianness =>
    match kind with
    | Standard_tagged_immediate | Standard_naked_immediate =>
      swap_bytes 2 a
    | Standard_naked_int8 => wrap 8 a
    | Standard_naked_int16 => wrap 16 (swap_bytes 2 a)
    | Standard_naked_int32 => wrap 32 (swap_bytes 4 a)
    | Standard_naked_int64 | Standard_naked_nativeint =>
      wrap 64 (swap_bytes 8 a)
    end
  end.

(* The amounts by which an integer of a kind is shifted: those from 0 up
   to, and not including, this bound. It is the width of the kind, but
   64 for the tagged immediates, which have 63 bits: OCaml's [lsl],
   [lsr] and [asr] are specified at the amount 63. These are the
   amounts at which Simplify computes the shift ([Number_adjuncts], at
   [integer_bit_width] and [with_shift]). *)
Definition shift_bound (kind : standard_int) : Z :=
  match kind with
  | Standard_tagged_immediate => 64
  | _ => int_width kind
  end.

(* [Int_shift], by an amount that is not negative. [Lsl] shifts left
   and wraps. [Lsr] shifts the unsigned reading right, and [Asr] the
   integer itself, which keeps its sign. The result of a right shift is
   wrapped too, so that every result is in range by its form; that
   changes nothing but an [Lsr] by 0, which is the integer shifted and
   not its unsigned reading (FlambdaPrimitiveLawsProofs.v,
   [eval_int_shift_asr] and [eval_int_shift_lsr]). *)
(* CR mshinwell: [Int_shift] has no value on an amount that is negative,
   or at or above [shift_bound]. Simplify says that such a shift is
   undefined, and that it cannot make it [Invalid]
   ([Simplify_binary_primitive], at [op_lhs_unknown] of the shifts); it
   folds one to zero ([Number_adjuncts.with_shift]), where the machine
   shifts by the amount modulo the size of the register on x86-64, so
   the two differ: on a shift by 64, which the machine does not do at
   all, and on an arithmetic shift right of a negative number.
   For the naked immediates the bound is 63, where it is 64 for the
   tagged ones, which are the same integers: Simplify folds a shift
   right by 63 of a negative naked immediate to 0 and the machine gives
   -1 (C1-9). The library documents that amount as unspecified for the
   untagged [int] and as specified for [int]. No value is what the
   documentation of the shifts says of these amounts; it would be
   wrong if a program is entitled to some answer there. Decision
   D18. *)
Definition eval_int_shift (width : Z) (op : int_shift_op) (a amount : Z)
    : Z :=
  match op with
  | Lsl => wrap width (Z.shiftl a amount)
  | Lsr => wrap width (Z.shiftr (unsigned width a) amount)
  | Asr => wrap width (Z.shiftr a amount)
  end.

Definition eval_int_comparison (width : Z) (c : int_comparison) (a b : Z)
    : bool :=
  match c with
  | Int_eq => a =? b
  | Int_neq => negb (a =? b)
  | Int_lt s => reading width s a <? reading width s b
  | Int_gt s => reading width s b <? reading width s a
  | Int_le s => reading width s a <=? reading width s b
  | Int_ge s => reading width s b <=? reading width s a
  end.

(* [Int_comp]: 1 or 0 for a comparison yielding a boolean; -1, 0 or 1 for
   one that behaves as the [compare] functions do. *)
Definition eval_int_comp (width : Z) (behaviour : int_comparison_behaviour)
    (a b : Z) : Z :=
  match behaviour with
  | Yielding_bool c => if eval_int_comparison width c a b then 1 else 0
  | Yielding_int_like_compare_functions s =>
    match reading width s a ?= reading width s b with
    | Lt => -1
    | Eq => 0
    | Gt => 1
    end
  end.

(* ======================================================================== *)
(* Arrays                                                                   *)
(* ======================================================================== *)

(* What the primitives of arrays compute on the elements of an array,
   given as a list, and on the kind that the array was made at. The
   array itself is a cell of the heap (FlambdaHeapSpec.v), or, for an
   immutable array, a value or what a symbol is bound to
   (FlambdaValueSpec.array_of), which [eval_prim] reads with the same
   functions; an immutable array has no kind, and only its length and
   its elements are read.

   An array keeps the kind it was made at, and each of its elements is
   a value that this kind holds ([array_element_ok]): a tagged
   immediate for [Array_immediates], anything of kind [Value] for the
   two others. The kind is kept because Simplify keeps it: the type
   that it gives a mutable array has the kind of the elements, and
   stays the type of the array across stores
   ([Flambda2_types.mutable_array], in
   [Simplify_variadic_primitive.simplify_make_array]); and
   [Simplify_common.specialise_array_kind] makes a load or a store at
   [Values] or at [Gc_ignorable_values] one at [Immediates] where that
   type says that the elements are immediates. So a store of a value
   that the kind of the array does not hold has no value here: it
   would make that type wrong.

   The array kind that an access carries ([Array_length],
   [Array_load], [Array_set]) is not looked at: every array kind of
   the model is one of values, and among those Simplify changes the
   kind of an access as just said. It is to matter when there are
   arrays of naked numbers, where Simplify gives [Invalid] for a load
   or a store at a kind of naked numbers of an array whose type has
   another kind of element.

   A load says what it takes the element to be ([array_load_kind]) and
   has no value on another: at [Load_immediates], on an element that
   is not a tagged immediate. A store says the same of the new value
   ([array_set_kind]). Whether a store is an initialisation or an
   assignment changes nothing. *)

(* The kind of array whose elements a load kind, and a set kind, take
   the element to be one of. *)
Definition array_kind_of_load_kind (load_kind : array_load_kind)
    : array_kind :=
  match load_kind with
  | Load_immediates => Array_immediates
  | Load_gc_ignorable_values => Array_gc_ignorable_values
  | Load_values => Array_values
  end.

Definition array_kind_of_set_kind (set_kind : array_set_kind) : array_kind :=
  match set_kind with
  | Set_immediates => Array_immediates
  | Set_gc_ignorable_values => Array_gc_ignorable_values
  | Set_values _ => Array_values
  end.

(* Whether an array of a kind holds a value:
   [Flambda_primitive.Array_kind.element_kinds], with the subkind of
   the immediates. *)
(* CR mshinwell: An array made at [Gc_ignorable_values] holds any value
   of kind [Value], as [Array_kind.element_kinds] says, and a load or a
   store at that kind takes any. The model has no notion of what the
   collector may ignore, so it gives a meaning to a store at this kind
   of a value that the collector must not ignore, which the machine
   does without telling the collector. The front end uses the kind for
   the stores of integers into an array of them ([Pintarray_set]) and
   for the arrays of values that are not in the heap. If such a store
   is to be undefined, the test here is to refuse more. Decided while
   the owner of the branch was away
   (middle_end/flambda2/rocq/status/P1.md). *)
Definition array_element_ok (kind : array_kind) (v : value) : bool :=
  match kind with
  | Array_immediates => is_tagged_immediate v
  | Array_gc_ignorable_values | Array_values =>
    kind_eqb (kind_of_value v) Value
  end.

(* [Make_array]: the elements of the array made are the arguments, each
   of which is a value that the kind holds. *)
(* CR mshinwell: A [Make_array] says nothing of its elements but what
   its array kind says. In the compiler the kind of the elements has a
   subkind, and Simplify meets the type of each argument with it and
   gives [Invalid] where they cannot agree
   ([Simplify_variadic_primitive.simplify_make_array]); the only
   subkind that the array kinds of the model give is that of the
   immediates, which is tested. The part of decision D25 that is open
   is the same question for [Make_block]. *)
Definition array_made (kind : array_kind) (vs : list value)
    : option (list value) :=
  if forallb (array_element_ok kind) vs then Some vs else None.

(* [Array_length]: the number of elements, a tagged immediate. It does
   not depend on the kind of the array nor on the kind that the
   primitive carries: [Simplify_unary_primitive.simplify_array_length]
   looks at neither. With [Float_array_opt_dynamic] the array may be
   one of floats or one of values; the compiled code reads the size in
   words either way, a float being a word on a 64-bit target, and the
   model has no array of floats. *)
Definition array_length_of (elements : list value) : option value :=
  let length := Z.of_nat (length elements) in
  if in_range (int_width Standard_tagged_immediate) length
  then Some (Value_const (Tagged_immediate length))
  else None.

(* The position in an array that an index is: the index is a tagged
   immediate, at least 0 and below the number of elements. *)
(* CR mshinwell: A load or a store at an index that the array has not
   got has no value. [Array_load] and [Array_set] are the accesses
   that test nothing: the front end puts a test of the bounds before
   one, which raises, unless the source asks for none
   ([Array.unsafe_get], [-unsafe]), and the machine reads or writes
   the word at the index. Simplify replaces a load at a known index
   out of the bounds of an immutable array of known length by
   [Invalid] ([Simplify_binary_primitive.simplify_array_load]); it
   says nothing of a mutable array. It would be wrong if a program
   that has a meaning reads out of the bounds of an array and does
   not use what it reads. Decided while the owner of the branch was
   away (middle_end/flambda2/rocq/status/P1.md). *)
Definition array_index (elements : list value) (index : value)
    : option nat :=
  let* i := int_of_value Standard_tagged_immediate index in
  if (0 <=? i) && (i <? Z.of_nat (length elements))
  then Some (Z.to_nat i)
  else None.

(* [Array_load]: the element at the index, if it is one that the load
   kind takes. *)
Definition array_loaded (load_kind : array_load_kind)
    (elements : list value) (index : value) : option value :=
  let* i := array_index elements index in
  let* v := nth_error elements i in
  if array_element_ok (array_kind_of_load_kind load_kind) v
  then Some v
  else None.

(* A list with the element at a position replaced. There is none if the
   list has no such position. *)
Fixpoint replace_nth {A : Type} (n : nat) (x : A) (l : list A)
    : option (list A) :=
  match n, l with
  | O, _ :: l => Some (x :: l)
  | S n, y :: l =>
    let* l' := replace_nth n x l in
    Some (y :: l')
  | _, [] => None
  end.

(* [Array_set]: the elements with the one at the index replaced by the
   new value, which must be a value that the set kind takes and one
   that the kind of the array holds. *)
Definition array_stored (set_kind : array_set_kind) (kind : array_kind)
    (elements : list value) (index new : value) : option (list value) :=
  if array_element_ok (array_kind_of_set_kind set_kind) new
     && array_element_ok kind new
  then
    let* i := array_index elements index in
    replace_nth i new elements
  else None.

(* ======================================================================== *)
(* The primitives                                                           *)
(* ======================================================================== *)

(* A value that is a symbol is bound. A primitive that reads its
   argument has no value on a symbol that is bound to nothing, because
   no observation has an answer there. This is the test for one that
   passes its argument on without reading it. *)
Definition bound_if_symbol (statics : static_env) (v : value) : bool :=
  match v with
  | Value_symbol s => is_some (lookup s (static_values statics))
  | _ => true
  end.

(* A boolean result is a naked immediate, 1 or 0. *)
Definition naked_bool (b : bool) : value :=
  Value_const (Naked_immediate (if b then 1 else 0)).

(* [Is_int]. With [variant_only], the argument is taken to be a variant:
   a tagged immediate or a block, and the primitive has no value on
   anything else. That is what Simplify assumes: it takes the argument
   to be a variant that is not null
   ([Flambda2_types.add_is_int_relation]), and
   [Provers.prove_is_int_generic_value] answers [Invalid] on closures,
   boxed numbers, strings and arrays. The machine computes the low bit
   of anything. Without [variant_only], the primitive also answers no
   on every other allocated value. It has no value on null, on poison,
   or on a symbol bound to nothing; on a poison constant Simplify folds
   it to 1. *)
(* CR mshinwell: With [variant_only], [Is_int] has no value on a closure,
   a boxed number, a string or an immutable array. The machine computes
   the low bit of the word and answers 0; Simplify answers [Invalid].
   That the front end applies the variant-only form to variants only is
   nowhere checked or written down. It would be wrong if code that the
   machine runs applies it to something else that is not ill-kinded:
   then Simplify removes code that runs, and the model, by making it
   undefined, does not say so. Decisions D5 and D22. *)
(* CR mshinwell: [Is_int] has no value on null, with or without
   [variant_only], where the machine answers 0. With [variant_only]
   Simplify makes it [Invalid]; without, Simplify claims nothing, and
   the model could as well answer 0. It has no value on poison either,
   where Simplify folds it to 1 and the backend makes poison a tagged
   immediate: that is right only if a poison is never the argument of a
   primitive that is executed. Decision D8. *)
Definition eval_is_int (statics : static_env) (variant_only : bool)
    (v : value) : option bool :=
  if is_tagged_immediate v then Some true
  else if
    if variant_only then is_some (block_of statics v)
    else is_allocated statics v
  then Some false
  else None.

(* [Is_null]. It has no value on poison or on a symbol bound to
   nothing; on a poison constant Simplify folds it to 0. *)
(* CR mshinwell: [Is_null] has no value on poison. Simplify folds it to 0
   on a poison constant ([Reg_width_const.is_null]) and the backend
   makes a poison of kind [Value] a tagged immediate, so the compiler
   takes it to be 0. No value is sound for that folding and is right if
   a poison is never the argument of a primitive that is executed; it
   would be wrong if one may be, when the model should rather say that
   poison is some tagged immediate. Decision D8 (which rules on the
   symbol bound to nothing, not on poison). *)
Definition eval_is_null (statics : static_env) (v : value) : option bool :=
  match v with
  | Value_const Null => Some true
  | _ =>
    if is_tagged_immediate v || is_allocated statics v then Some false
    else None
  end.

(* Whether a constant is a naked number of a boxable kind. *)
Definition is_number_of_kind (kind : boxable_number) (c : const) : bool :=
  match kind, c with
  | Boxable_naked_float32, Naked_float32 _
  | Boxable_naked_float, Naked_float _
  | Boxable_naked_int32, Naked_int32 _
  | Boxable_naked_int64, Naked_int64 _
  | Boxable_naked_nativeint, Naked_nativeint _
  | Boxable_naked_vec128, Naked_vec128 _
  | Boxable_naked_vec256, Naked_vec256 _
  | Boxable_naked_vec512, Naked_vec512 _
  | Boxable_naked_mask, Naked_mask _ =>
    true
  | _, _ => false
  end.

(* What is known of a tag or a size is right. *)
Definition known_is (known : option Z) (actual : Z) : bool :=
  match known with
  | Some expected => expected =? actual
  | None => true
  end.

(* [Block_load]: the field of an immutable block of values, the first
   being field 0. It has no value on what is not a block; on a block
   whose tag or whose number of fields is not the one the access kind
   gives, where it gives one; on a field that the block has not got; on
   a field that is not of kind [Value]; or, where the access kind says
   that the field is an immediate, on one that is not a tagged
   immediate. Simplify
   ([Simplify_unary_primitive.simplify_immutable_block_load0]) takes the
   block to have that tag and that field only where it does not already
   know the field, when it reads it whatever the tag; it does not use
   the size.

   The mutability of the load is not looked at here. It says what
   Simplify may take of the load where it simplifies the primitive:
   one marked [Immutable] or [Immutable_unique] may be shared with
   another of the same field and replaced by what is known of the
   field, and one marked [Mutable] is neither shared nor replaced
   there ([Simplify_unary_primitive.simplify_mutable_block_load] keeps
   one whose argument is not a constant, and makes one of a constant
   [Invalid], where the load has no value here either). That is not
   all that Simplify does with a load marked [Mutable]. Its flow
   analysis records each [Make_block], whatever its mutability, and
   each load whose block is a variable, with its mark
   ([Flow_acc.record_let_binding]; a load from a symbol is not
   recorded). For a [Make_block] whose variable the analysis requires
   and does not class as escaping
   ([Mutable_unboxing.blocks_to_unbox]), it removes the block,
   whatever its mutability, and replaces each recorded load from it by
   what the field holds at that point, whatever the load is marked; a
   load of a field that the block has not got, or that holds a value
   of another kind than the load's, it makes [Invalid]. It is not a
   test of the block: the machine reads the field
   ([To_cmm_primitive.block_load]), and a block that is a value, or
   that a symbol is bound to, is immutable, so that a load marked
   [Mutable] from one, which is what [%field0] of the source makes
   when it is applied to a tuple, reads what the block was made with.
   ([fst] and [snd] of the standard library are [%field0_immut] and
   [%field1_immut], and make loads marked [Immutable].)

   This function is not all of [Block_load]. A block that can be
   written is a cell of the heap, made by [Make_block_with_identity]
   and written by [Block_set], which has an effect. Its value is a
   location, and this function has no value on a location. A load from
   a location is run on the heap (FlambdaHeapSpec.exec_unary_on_cell),
   and there the mark of the load is looked at, against the mutability
   that the cell was made with (FlambdaHeapSpec.load_allowed): that
   test allows a load marked [Mutable] on a block cell of either
   mutability, and allows none marked [Immutable] or
   [Immutable_unique] on a cell made [Mutable]. Where it allows the
   load, the load may still have no value, for the tag, the size or
   the field as here; and it has none on a cell that is an array. In
   the compiler the effects of a load go by its mark alone
   ([Flambda_primitive.effects_and_coeffects]: a load marked [Mutable]
   has a coeffect). *)
(* CR mshinwell: [Block_load] has no value on a block whose tag or whose
   number of fields is not the one the access kind gives, nor, with
   [Immediate], on a field that is not a tagged immediate. The machine
   reads the field whatever the three are. Simplify uses the tag on one
   of its two paths only, never the size, and reads a field that is not
   an immediate under [Immediate]; nothing in the compiler says what an
   access kind promises of the block, or checks it. It would be wrong
   if the compiler makes a load whose access kind disagrees with the
   block that reaches it: the model then calls undefined a load that
   the compiler means. Decisions D15 and D22. *)
Definition eval_block_load (statics : static_env) (kind : block_access_kind)
    (field : Z) (v : value) : option value :=
  match kind with
  | Block_access_values tag size field_kind =>
    let* '(block_tag, fields) := block_of statics v in
    if known_is tag block_tag
       && known_is size (Z.of_nat (length fields))
       && (0 <=? field)
    then
      let* loaded := nth_error fields (Z.to_nat field) in
      if
        match field_kind with
        | Any_value => kind_eqb (kind_of_value loaded) Value
        | Immediate => is_tagged_immediate loaded
        end
      then Some loaded
      else None
    else None
  end.

(* [Reinterpret_64_bit_word], between a tagged immediate and an int64.
   The machine word of the tagged immediate [i] is [2 * i + 1].
   [Tagged_int63_as_unboxed_int64] is that word as an int64.
   [Unboxed_int64_as_tagged_int63] is the tagged immediate whose word
   is the int64 with its lowest bit set: the int64 halved, towards
   minus infinity. The backend leaves the word as it is for the first
   and sets the lowest bit for the second
   ([To_cmm_primitive.unary_primitive]); Simplify computes [2 * i + 1],
   and a logical shift to the right by one bit, read as an integer of
   63 bits, which is the same half ([Simplify_unary_primitive], the
   two modules [Simplify_reinterpret_] between these integers).
   The first has no value on a value that is not a tagged immediate,
   where the machine would give the address: Simplify makes it
   [Invalid] there, as it asks the type of the argument to be that of
   a tagged immediate. *)
Definition eval_reinterpret_64_bit_word
    (reinterpret : reinterpret_64_bit_word) (v : value) : option value :=
  match reinterpret with
  | Tagged_int63_as_unboxed_int64 =>
    let* i := int_of_value Standard_tagged_immediate v in
    Some (Value_const (Naked_int64 (2 * i + 1)))
  | Unboxed_int64_as_tagged_int63 =>
    let* word := int_of_value Standard_naked_int64 v in
    Some (Value_const (Tagged_immediate (word / 2)))
  end.

(* A unary primitive applied to a value.
   - [Get_tag] is the tag of a block, and has no value on anything else,
     a closure, a boxed number, a string and an immutable array
     included: Simplify takes its argument to be a variant that is not
     null ([Flambda2_types.add_get_tag_relation]).
   - [Array_length] is the number of elements of an immutable array,
     one that a primitive made or one that a symbol is bound to
     ([array_length_of], above), and has no value on anything else. An
     array of the heap is a location, which FlambdaHeapSpec.v reads.
   - [String_length] is the number of bytes of an immutable string, and
     has no value on anything else: Simplify makes it [Invalid] where
     its argument cannot be a string
     ([Simplify_unary_primitive.simplify_string_length]). A string so
     long that its length is not a naked immediate has none; the
     compiler has no such string.
   - [Opaque_identity] is the identity, on a value of the kind it
     carries that is not a symbol bound to nothing.
   - [Box_number] makes a boxed number of a naked number of the kind it
     carries, and [Unbox_number] is the naked number inside a boxed
     number of that kind. Neither looks at the number: it is not
     restricted to a range. Neither has a value on poison: a poison
     constant is not boxed, and a boxed poison, which is a boxed number
     (FlambdaValueSpec.v), is not unboxed, as [is_number_of_kind] goes
     by the constructor of the constant.
   - [Unary_int_arith] is on an integer of the kind it carries, and
     gives one.
   - [Num_conv] changes an integer of the kind [src] into the integer
     of the kind [dst] that is the same modulo two to the width of
     [dst]: the same integer where [dst] holds it, as it does where it
     is at least as wide as [src], and the integer wrapped where it
     does not. This is what Simplify folds it to
     ([Simplify_unary_primitive.Make_simplify_int_conv], with the
     [to_immediate], [to_naked_int8], ... of [Number_adjuncts], each of
     which keeps the low bits of the number and extends their sign),
     and what the backend computes
     ([Cmm_helpers.Scalar_type.Integral.static_cast]: nothing where
     the destination holds every number of the source, a sign
     extension of the low bits where it does not). Between the tagged
     and the naked immediates it is [Untag_immediate] and
     [Tag_immediate].
   - [Boolean_not] is the negation of a boolean of the source, which is
     the tagged immediate 0 or 1: 1 for 0 and 0 for 1. It has no value
     on another tagged immediate, nor on anything else.
   - [Untag_immediate] and [Tag_immediate] change a tagged immediate into
     the naked immediate that is the same integer, and back.
   - [Reinterpret_64_bit_word] reads the 64 bits of one integer as
     another ([eval_reinterpret_64_bit_word], above). *)
(* CR mshinwell: [Get_tag] has no value on what is not a block: a tagged
   immediate, null, a closure, a boxed number, a string, an immutable
   array. On anything allocated the machine reads the tag in the
   header. Simplify makes it [Invalid] on null and on a boxed number,
   and leaves it alone on a tagged immediate; the unboxing of variants
   records the tag of a scrutinee that may be an immediate. It would be
   wrong if the compiler makes a [Get_tag] that is executed on a
   closure, a boxed number, a string or an array and uses the result.
   Decisions D5 and D22. *)
(* CR mshinwell: [Box_number] has no value on a poison constant, and
   [Unbox_number] none on a boxed number whose contents are poison,
   although such a box is a boxed number for [Is_null] and [Is_int]
   (FlambdaValueSpec.v). Nothing in the compiler says what boxing a
   poison means when it is executed; the backend makes a poison some
   number of its kind, which it would box and unbox like another. It
   would be wrong if a poison may be boxed where the code is executed
   and the box is then only passed on, not read. Decision D21. *)
(* CR mshinwell: [Boolean_not] has no value on a tagged immediate other
   than 0 and 1. Simplify makes it [Invalid] where its argument cannot
   be 0 or 1 ([Simplify_unary_primitive.simplify_boolean_not]), so the
   model cannot give it a value there. The machine flips one bit of
   the word ([Cmm_helpers.mk_not]), which gives the integer with its
   lowest bit flipped. The front end makes the primitive from [not] of
   the source, whose argument has the type [bool]; nothing checks that
   it is given a boolean. It would be wrong if code that is executed
   applies it to another integer and uses the result: then Simplify
   removes code that runs, and the model, by making it undefined, does
   not say so. Decision D38. *)
Definition eval_unary_primitive (statics : static_env) (p : unary_primitive)
    (v : value) : option value :=
  match p with
  | Block_load kind _ field => eval_block_load statics kind field v
  | Is_int variant_only =>
    option_map naked_bool (eval_is_int statics variant_only v)
  | Is_null => option_map naked_bool (eval_is_null statics v)
  | Get_tag =>
    let* '(tag, _) := block_of statics v in
    Some (Value_const (Naked_immediate tag))
  (* The length of an immutable array, a value or what a symbol is
     bound to. An array that can be written is a cell of the heap, and
     has no value here (the section "Arrays"). *)
  | Array_length _ =>
    let* elements := array_of statics v in
    array_length_of elements
  | String_length =>
    let* bytes := string_of statics v in
    let length := Z.of_nat (length bytes) in
    if in_range (int_width Standard_naked_immediate) length
    then Some (Value_const (Naked_immediate length))
    else None
  | Opaque_identity kind =>
    if kind_eqb (kind_of_value v) kind && bound_if_symbol statics v
    then Some v
    else None
  | Unary_int_arith kind op =>
    let* a := int_of_value kind v in
    Some
      (Value_const
         (const_of_int kind (eval_unary_int_arith kind op a)))
  | Num_conv src dst =>
    let* i := int_of_value src v in
    Some (Value_const (const_of_int dst (wrap (int_width dst) i)))
  | Boolean_not =>
    let* i := int_of_value Standard_tagged_immediate v in
    if i =? 0 then Some (Value_const (Tagged_immediate 1))
    else if i =? 1 then Some (Value_const (Tagged_immediate 0))
    else None
  | Unbox_number kind =>
    let* c := boxed_number_of statics v in
    if is_number_of_kind kind c then Some (Value_const c) else None
  | Box_number kind =>
    match v with
    | Value_const c =>
      if is_number_of_kind kind c then Some (Value_boxed_number c) else None
    | _ => None
    end
  | Untag_immediate =>
    let* i := int_of_value Standard_tagged_immediate v in
    Some (Value_const (Naked_immediate i))
  | Tag_immediate =>
    let* i := int_of_value Standard_naked_immediate v in
    Some (Value_const (Tagged_immediate i))
  | Reinterpret_64_bit_word reinterpret =>
    eval_reinterpret_64_bit_word reinterpret v
  end.

(* [Flambda_primitive.byte_width_of_string_accessor_width]: how many
   bytes a load reads. *)
Definition byte_width_of_string_accessor_width
    (width : string_accessor_width) : nat :=
  match width with
  | Eight | Eight_signed => 1%nat
  | Sixteen | Sixteen_signed => 2%nat
  | Thirty_two => 4%nat
  | Sixty_four => 8%nat
  end.

(* [String_or_bigstring_load] of an integer from an immutable string.
   The index is a naked nativeint, and is that of a byte, the first
   being at index 0, whatever the width. The load reads as many bytes as
   the width has, from the one at the index on, the least significant
   first: the model is of a little-endian target, as the two 64-bit
   targets of the compiler are ([Arch.big_endian] is [false] for both).
   With [Eight] and [Sixteen] the result is a naked immediate, of what
   was read without a sign, from 0 to 255 and to 65535. With the others
   it is the integer of the width that has the bits read: a naked int8
   for [Eight_signed], a naked int16 for [Sixteen_signed], a naked int32
   for [Thirty_two] and a naked int64 for [Sixty_four]. This is
   [To_cmm_primitive.string_like_load], with the loads of
   [Cmm_helpers.unaligned_load_16] and the like, and the kinds are those
   of [Flambda_primitive.result_kind_of_binary_primitive'].
   It has no value on what is not a string, or unless the string has
   every byte that is read: the machine would read whatever is there,
   and the front end makes such a load after a test of the index
   ([Lambda_to_flambda_primitives.string_like_load]), or without one
   for [String.unsafe_get] and the like. Simplify does not compute it
   ([Simplify_binary_primitive.simplify_string_or_bigstring_load]). *)
(* CR mshinwell: the byte after the last of a string is one of the
   string's block in the compiler, and is 0, so that a load of two bytes
   from the last index has a value on the machine. It has none here:
   the front end's test refuses it, and an unsafe load that reads it is
   taken to be a mistake of the program. Should it be 0? *)
(* CR mshinwell: a string of the model is an immutable value, so this
   load gives the byte the string was made with, whenever it is done.
   The compiler erases the conversions between bytes and strings before
   Flambda 2 ([Lambda_to_lambda_transforms]: [Pbytes_to_string] and
   [Pbytes_of_string] applied to an argument become the argument), so
   that a string of the compiler's can be the block of bytes that are
   written later; and [To_cmm] moves a load from a string, which has no
   effect and no coeffect ([Flambda_primitive]), past such a write
   (X5-3). A string made from bytes by an erased conversion is outside
   the model, which has no bytes: the conversion to the model refuses
   every primitive on bytes, but cannot see an erased conversion. *)
Definition eval_string_load (statics : static_env)
    (width : string_accessor_width) (v1 v2 : value) : option value :=
  let* bytes := string_of statics v1 in
  let* index := int_of_value Standard_naked_nativeint v2 in
  let count := byte_width_of_string_accessor_width width in
  if (0 <=? index) && (index + Z.of_nat count <=? Z.of_nat (length bytes))
  then
    let read :=
      little_endian (firstn count (skipn (Z.to_nat index) bytes))
    in
    Some
      (Value_const
         match width with
         | Eight | Sixteen => Naked_immediate read
         | Eight_signed => Naked_int8 (wrap 8 read)
         | Sixteen_signed => Naked_int16 (wrap 16 read)
         | Thirty_two => Naked_int32 (wrap 32 read)
         | Sixty_four => Naked_int64 (wrap 64 read)
         end)
  else None.

(* [Phys_equal]: whether two values of kind [Value] are the same value.
   The compiler compares the two machine words
   ([To_cmm_primitive.phys_equal]), which for two tagged immediates is
   whether they are the same integer. It is what [=] and [<>] at type
   [int] of the source become ([Lambda_to_flambda_primitives], at
   [Pphys_equal]), as well as [==] and [!=]. Simplify folds it by
   [Provers.prove_physical_equality], which on two constants answers
   whether they are the same constant.

   It has a value on two tagged immediates: whether they are the same
   integer. And on a tagged immediate against an allocated value (a
   block, a closure, a boxed number, a string, an immutable array, or
   a symbol bound to one): they are not the same, as the word of the
   one is odd and that of the other a pointer, and as
   [prove_physical_equality] answers.

   An imported symbol ([FlambdaValueSpec.imported_of]) of the class of
   identities or of data is not a tagged immediate either: it is a
   pointer ([FlambdaValueSpec.is_imported_pointer]). Of one of the
   class [Import_unknown] nothing is known, and the comparison has no
   value on it against anything.

   It has a value where one of the two is an identity: an imported
   symbol of the class [Import_identity]
   ([FlambdaValueSpec.identity_of]). Two identities are the same when
   they are one symbol: [prove_physical_equality] answers so of any two
   symbols. An identity is not an allocated value (a block, a closure,
   a boxed number, a string, an immutable array, or a symbol bound to
   one), and is not an imported symbol of the class [Import_data]; of
   one of the class [Import_unknown] it is not known whether it is. This
   is what a handler does to tell which exception it has caught: it
   compares the exception, or its first field, with the symbol of a
   predefined exception (lambda/matching.ml,
   [combine_extension_constructor]), and what it caught may be a block:
   an exception with arguments.

   It has no value on anything else. So an imported symbol of the class
   [Import_data] is as an immutable allocated value is: the comparison
   has no value on it against an allocated value, against another
   imported symbol of that class, or against itself. And an identity
   against null, poison, a number that is not a value or a symbol that
   is not bound has no value, as a tagged immediate against them has
   none. *)
(* CR mshinwell: [Phys_equal] has no value on two allocated values, on
   null or on poison, where the machine compares any two words. This is
   a first version, and not what the primitive is to mean in the end.
   - On two allocated values, what it means is part of the design of
     the heap, which is to extend this definition. The allocated values
     of the model have no identity, and the compiler shares equal
     immutable values (it makes one of two equal [Make_block]s or
     [Box_number]s, and lifts constants), which turns an answer of 0
     into 1. Simplify answers 1 on the same variable or symbol twice,
     and 0 on two different symbols and on allocated values of
     different sorts.
   - On null, the machine has the word 0, equal to itself and to no
     tagged immediate or pointer, and Simplify folds two nulls to 1 and
     a null against another constant or a symbol to 0. No value here
     as for [Is_int] on null, until the model says what null is.
   - On poison, Simplify folds two poisons of the same kind and name to
     1 and a poison against any other constant or a symbol to 0
     ([Reg_width_const.equal]), and the backend makes a poison of kind
     [Value] a tagged immediate, which may be the other argument. No
     value is sound for both, and is right only if a poison is never
     the argument of a [Phys_equal] that is executed.
   No value is conservative: it would be wrong only in that nothing is
   then proved of a program that compares such values, as library code
   does with [==]. Decision D19. *)
(* CR mshinwell: [Phys_equal] answers 0 of an identity against an
   allocated value of the unit and against an import that is data, and
   of two identities with different symbols. The machine code does;
   Simplify proves it only of two symbols, or where the shapes of the
   two types differ. The reason it is right: an identity is made once
   (by the runtime for a predefined exception, by the unit that
   declares an exception otherwise) and is never copied or shared, so
   nothing that a unit allocates, and nothing that Simplify shares or
   lifts, can be it. That the compiler shares equal immutable values
   (discrepancy R2-21) is about immutable structure, which an identity is
   not. It rests on two things that are not checked here. One is that
   the class is given to nothing but an exception: the conversion from
   the compiler's terms decides it, from the symbol alone, and is to
   give it to the predefined exceptions only until something can check
   more. The other is that two symbols of that class are two objects:
   [exception E = Not_found] in another unit makes no second symbol,
   only another name for the first. For an import that is data there
   is no such reason, since Simplify may know its contents from the
   other unit and share it with a block of this one, and the comparison
   has no value. Decision 2 of requests/C5-imported-symbols.md. *)
Definition eval_phys_equal (statics : static_env) (v1 v2 : value)
    : option bool :=
  match
    int_of_value Standard_tagged_immediate v1,
    int_of_value Standard_tagged_immediate v2
  with
  | Some a, Some b => Some (a =? b)
  | Some _, None =>
    if is_allocated statics v2 || is_imported_pointer statics v2
    then Some false
    else None
  | None, Some _ =>
    if is_allocated statics v1 || is_imported_pointer statics v1
    then Some false
    else None
  | None, None =>
    match identity_of statics v1, identity_of statics v2 with
    | Some s1, Some s2 => Some (Pos.eqb s1 s2)
    | Some _, None =>
      if is_allocated statics v2 || is_imported_pointer statics v2
      then Some false
      else None
    | None, Some _ =>
      if is_allocated statics v1 || is_imported_pointer statics v1
      then Some false
      else None
    | None, None => None
    end
  end.

(* A binary primitive applied to two values. For [Int_arith] and
   [Int_comp], both are integers of the kind the primitive carries. For
   [Int_shift], the first is one, and the second, the amount, a naked
   immediate. The result of a comparison, and of [Phys_equal], is a
   naked immediate: for [Phys_equal], 1 or 0 as the answer of [Phys_eq]
   is yes or no, and the other way round for [Phys_neq]. *)
Definition eval_binary_primitive (statics : static_env)
    (p : binary_primitive) (v1 v2 : value) : option value :=
  match p with
  (* A load from an immutable array, a value or what a symbol is bound
     to: the element at the index, where the index is one that the
     array has and the element one that the load kind takes
     ([array_loaded]). The array kind and the mark that the load
     carries are not looked at. An array that can be written is a cell
     of the heap, and has no value here (the section "Arrays"). *)
  (* CR mshinwell: An immutable array is read at any load kind that
     its elements fit, whatever kind it was made at: a table of tagged
     immediates has a value read at [Load_values], and so has an array
     value made at [Array_immediates]. The compiler's constant has no
     kind either ([Static_const.Immutable_value_array]); the symbol has
     the
     type of an array of the kind that Simplify made it for
     (simplify/simplify_switch_expr.ml,
     [rebuild_mergeable_argument]), and Simplify makes no load from it
     at another kind. Reading it at a wider kind is what a load at
     [Values] of an [int array] does, and what is done here for the
     arrays of the heap. It would be wrong if a load at a kind other
     than the one of the symbol's type had to be [Invalid]. Section 3
     of requests/P1-immutable-arrays.md. *)
  | Array_load _ load_kind _ =>
    let* elements := array_of statics v1 in
    array_loaded load_kind elements v2
  | String_or_bigstring_load width => eval_string_load statics width v1 v2
  | Phys_equal op =>
    let* same := eval_phys_equal statics v1 v2 in
    Some
      (naked_bool
         match op with
         | Phys_eq => same
         | Phys_neq => negb same
         end)
  | Int_arith kind op =>
    let* a := int_of_value kind v1 in
    let* b := int_of_value kind v2 in
    let* result := eval_int_arith (int_width kind) op a b in
    Some (Value_const (const_of_int kind result))
  | Int_shift kind op =>
    let* a := int_of_value kind v1 in
    let* amount := int_of_value Standard_naked_immediate v2 in
    if (0 <=? amount) && (amount <? shift_bound kind)
    then
      Some
        (Value_const
           (const_of_int kind (eval_int_shift (int_width kind) op a amount)))
    else None
  | Int_comp kind behaviour =>
    let* a := int_of_value kind v1 in
    let* b := int_of_value kind v2 in
    Some
      (Value_const
         (Naked_immediate (eval_int_comp (int_width kind) behaviour a b)))
  end.

(* A variadic primitive applied to values. [Make_block] makes an
   immutable block of its arguments, with the tag it carries. It has no
   value if an argument is not of kind [Value], or is a symbol that is
   bound to nothing. A block of no fields is
   made like another: the compiler's backend refuses to allocate one
   ([To_cmm_primitive.check_alloc_fields]) and relies on Simplify's
   having made it a symbol, which is an obligation of the compiler and
   not a reason for the term to be undefined.
   [Make_immutable_array] makes an immutable array of its arguments
   ([Value_immutable_array]): the compiler's [Make_array] at the
   mutability [Immutable]. It has no value if an argument is not a
   value that its array kind holds ([array_made]), or is a symbol that
   is bound to nothing. The array made does not keep the kind. An
   array of no elements is made like another, and is told from no
   other: no array value has an identity. *)
(* CR mshinwell: A [Make_block] says nothing of its fields but that each
   is of kind [Value]: the block kind of the model does not have the subkind
   that the compiler gives each field, and the conversion drops it. So
   nothing is undefined here by a field's subkind. The checks of the
   arguments' kinds and of symbols being bound still apply. In the
   compiler Simplify meets each argument that is a variable with the
   subkind and gives [Invalid] where they cannot agree, the subkinds
   come from the types of the source, and the backend ignores them.
   That the subkind of a field has no bearing on what the program
   computes is not proved.
   The tool reads every field of a [Make_block] at block kind [Values]
   as any value; this is provisional. Decision D25 is decided at
   parameters (FlambdaSubkindSpec.v) and open for the fields of a made
   block: whether the subkinds of fields are
   dropped, as now, or tested as those of parameters are, and then
   whether a field that is not of its subkind makes the block
   undefined. *)
Definition eval_variadic_primitive (statics : static_env)
    (p : variadic_primitive) (vs : list value) : option value :=
  match p with
  | Make_block (Block_kind_values tag) =>
    if forallb (fun v => kind_eqb (kind_of_value v) Value) vs
       && forallb (bound_if_symbol statics) vs
    then Some (Value_block tag vs)
    else None
  | Make_immutable_array kind =>
    let* elements := array_made kind vs in
    if forallb (bound_if_symbol statics) vs
    then Some (Value_immutable_array elements)
    else None
  end.

(* The value of a primitive applied to the values of its arguments, if it
   has one. *)
Definition eval_prim (statics : static_env) (p : prim) (vs : list value)
    : option value :=
  match p, vs with
  | Unary p, [v] => eval_unary_primitive statics p v
  | Binary p, [v1; v2] => eval_binary_primitive statics p v1 v2
  | Variadic p, vs => eval_variadic_primitive statics p vs
  | _, _ => None
  end.
