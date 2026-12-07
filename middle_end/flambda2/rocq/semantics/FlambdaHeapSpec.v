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

(* The heap of the machine, and what each primitive does to it.

   The compiler has no heap of its own: this one is the model's. The machine
   of FlambdaSemanticsSpec.v runs the primitives defined here
   (FlambdaSemanticsLetSpec.exec_named, by [exec_prim]). The file defines:
   - the heap, a finite map from locations to cells ([heap], [cell],
     [cell_of]), and the read record of a state ([read_record]);
   - allocation ([fresh_location]);
   - loads from fields and stores into them ([load_field], [store_field]),
     physical equality where a value is a location
     ([eval_phys_equal_location]), the primitives of the heap
     ([exec_heap_primitive]), which loads a cell allows ([load_allowed]),
     and what the other primitives do where they are given a location;
   - [exec_prim], what any primitive does on a heap, built on
     FlambdaPrimitiveSpec.eval_prim. Mutable arrays of values are cells
     ([Cell_array]); what their four primitives compute on the elements is
     in the section "Arrays" of FlambdaPrimitiveSpec.v.
   The laws of the heap, with the definitions they are stated with, are in
   FlambdaHeapLawsSpec.v; the section "FlambdaHeapSpec.v" of README.md in
   this folder says what they are for. The README.md of
   middle_end/flambda2/rocq/ explains the terms "the machine" and "read
   record". *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlOption OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaContainerTypesSpec
  FlambdaValueSpec FlambdaPrimitive FlambdaPrimitiveSpec.
Import ListNotations.

Local Open Scope Z_scope.

(* ======================================================================== *)
(* The heap                                                                 *)
(* ======================================================================== *)

(* What a location is bound to: a block of values that has an identity,
   mutable or not ([cell_mutability], FlambdaPrimitive.v), or a
   mutable array of values, with the kind it was made at. Blocks and
   arrays made [Immutable] have no identity and are not cells, and the
   compiler has no array that is [Immutable_unique], so an array cell is
   always mutable. *)
Inductive cell : Type :=
  | Cell_block (mut : cell_mutability) (tag : Z) (fields : list value)
  | Cell_array (kind : array_kind) (elements : list value).

(* The heap: a finite map of FlambdaContainerTypesSpec.v from locations to
   cells. A
   write adds a new binding in front. *)
Definition heap : Type := list (location * cell).

Definition empty_heap : heap := [].

(* What the loads that read memory as immutable have read: a location,
   after a symbol is resolved, with one field of a block or with the whole
   of the bytes or of the elements. Order and repetition mean nothing. No
   step adds to the record or looks at it (decisions D49 and D52). *)
Inductive read_extent : Type :=
  | Read_field (i : nat)
  | Read_whole.

Definition read_record : Type := list (location * read_extent).

Definition no_reads : read_record := [].

(* A read record that the context determines. *)
Abbreviation rd_ := _ (only parsing).

(* A value as a cell: a location, and what the heap binds it to. *)
Definition cell_of (h : heap) (v : value) : option cell :=
  match v with
  | Value_location l => lookup l h
  | _ => None
  end.

(* ======================================================================== *)
(* Allocation                                                               *)
(* ======================================================================== *)

(* A location that the heap does not bind. It is
   FlambdaFreshNameSpec.fresh_name of the domain of the heap
   ([FlambdaHeapMachineSpec.fresh_location_fresh_name_statement]), written
   out because that file comes after the machine. Of this function, use only
   [fresh_location_statement] and [fresh_location_keys_statement], and not
   the number of the location. *)
Definition fresh_location (h : heap) : location :=
  Pos.succ (fold_right Pos.max xH (domain h)).

(* ======================================================================== *)
(* The primitives of the heap                                               *)
(* ======================================================================== *)

(* The field [field] of a block of values with this tag and these fields,
   under the checks of FlambdaPrimitiveSpec.eval_block_load. *)
Definition load_field (kind : block_access_kind) (field : Z) (block_tag : Z)
    (fields : list value) : option value :=
  match kind with
  | Block_access_values tag size field_kind =>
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

(* The fields with [field] replaced by [new], under the same checks: the
   tag and the size match those that the access kind gives, where it gives
   them, the block has the field, and the new value has kind [Value], and
   is a tagged immediate where the access kind says so. *)
Definition store_field (kind : block_access_kind) (field : Z) (new : value)
    (block_tag : Z) (fields : list value) : option (list value) :=
  match kind with
  | Block_access_values tag size field_kind =>
    if known_is tag block_tag
       && known_is size (Z.of_nat (length fields))
       && (0 <=? field)
       && match field_kind with
          | Any_value => kind_eqb (kind_of_value new) Value
          | Immediate => is_tagged_immediate new
          end
    then replace_nth (Z.to_nat field) new fields
    else None
  end.

Definition is_location (v : value) : bool :=
  match v with
  | Value_location _ => true
  | _ => false
  end.

(* [Phys_equal] where one of the two values is a location. Two locations
   are equal when they are the same location. A location differs from a
   tagged immediate in its range ([int_of_value]), from an immutable
   allocated value, and from an imported symbol of the class
   [Import_identity] or [Import_data]. Against anything else there is no
   answer, including an import of the class [Import_unknown] (decision
   D41). Where neither value is a location, [exec_bound_prim] uses
   FlambdaPrimitiveSpec.eval_phys_equal (decision D19; decision 3 of
   requests/C4-heap.md; discrepancies C4-3 and R2-21). *)
Definition eval_phys_equal_location (statics : static_env) (v1 v2 : value)
    : option bool :=
  match v1, v2 with
  | Value_location l1, Value_location l2 => Some (Pos.eqb l1 l2)
  | Value_location _, v | v, Value_location _ =>
    if is_some (int_of_value Standard_tagged_immediate v)
       || is_allocated statics v || is_imported_pointer statics v
    then Some false
    else None
  | _, _ => None
  end.

Definition unit_value : value := Value_const (Tagged_immediate 0).

(* What a primitive of the heap does: its value and the heap after.
   - [Make_block_with_identity] binds a fresh location to a block holding
     the arguments, which must have kind [Value].
   - [Block_set] replaces a field of a block made mutable; its value is
     unit.
   - [Make_mutable_array] binds a fresh location to an array of the kind
     it carries, holding the arguments: at least one, each a value that
     the kind holds (FlambdaPrimitiveSpec.array_made).
   - [Array_set] replaces an element of an array, under the checks of
     FlambdaPrimitiveSpec.array_stored; its value is unit.
   Each has no value on anything else. *)
(* CR mshinwell: [Block_set] has no value on a block that was not made
   [Mutable]: an immutable block, a symbol, an [Immutable_unique] cell.
   The machine would write; Simplify keeps the facts it has about the
   block. The front end makes no such store: every store of lambda/ is
   into a record with a mutable field, a [ref], an object, a copy made
   by [Pduprecord] or a placeholder of tail-modulo-cons. [init] does not
   change what the store does. The front end makes no [Block_set]
   marked [Initialization]: the only stores that it marks so are those
   of tail-modulo-cons (lambda/tmc.ml), which are stores at a computed
   field and come as the compiler's
   [Array_set (Values, Values Initialization)] on the block, seen
   through [Opaque_identity]
   (from_lambda/lambda_to_flambda_primitives.ml). Here an [Array_set]
   on a block has no value. The conversion refuses the set kind that
   is marked so, which would be [Set_values Initialization], where the
   term that it is given carries the mark. A term read from the text
   that the compiler prints carries it: the text writes the set kind
   of such a store with its mark, and the reader takes it
   (tests/semantics/text_is_term/first_write_of_a_cell.ml is of a
   function that has one), so the conversion refuses the store and the
   unit is not checked. If the text of such a store on a block writes
   no set kind, the store is read as an assignment and converted, and
   a run that comes to that store is undefined (decision 4). Decision
   5 of requests/C4-heap.md. *)
(* CR mshinwell: [Make_mutable_array] of no argument has no value. The
   compiler does not allocate the empty array: [Closure_conversion]
   makes a [Pmakearray] of no argument the one static empty array of
   its kind ([Static_const.empty_array]), whatever its mutability, so
   two empty arrays of a program may be physically equal, and a
   location for each would tell them apart. No term that the front end
   makes has a [Make_array] of no argument. It would be wrong if a
   pass comes to make one and the term is executed. Decided while the
   owner of the branch was away
   (middle_end/flambda2/rocq/status/P1.md). *)
Definition exec_heap_primitive (statics : static_env) (h : heap)
    (p : heap_primitive) (vs : list value) : option (value * heap) :=
  match p, vs with
  | Make_block_with_identity mut tag, vs =>
    if forallb (fun v => kind_eqb (kind_of_value v) Value) vs
    then
      let l := fresh_location h in
      Some (Value_location l, (l, Cell_block mut tag vs) :: h)
    else None
  | Block_set kind _ field, [v; new] =>
    match v with
    | Value_location l =>
      match lookup l h with
      | Some (Cell_block Cell_mutable tag fields) =>
        let* fields' := store_field kind field new tag fields in
        Some (unit_value, (l, Cell_block Cell_mutable tag fields') :: h)
      | _ => None
      end
    | _ => None
    end
  | Make_mutable_array kind, _ :: _ =>
    let* elements := array_made kind vs in
    let l := fresh_location h in
    Some (Value_location l, (l, Cell_array kind elements) :: h)
  | Array_set _ set_kind, [v; index; new] =>
    match v with
    | Value_location l =>
      match lookup l h with
      | Some (Cell_array kind elements) =>
        let* elements' := array_stored set_kind kind elements index new in
        Some (unit_value, (l, Cell_array kind elements') :: h)
      | _ => None
      end
    | _ => None
    end
  | _, _ => None
  end.

(* The check of mutability of a load with this mark, on a cell made with
   this mutability: a load marked [Mutable] passes on any cell, and one
   marked [Immutable] or [Immutable_unique] only on a cell made
   [Immutable_unique]. *)
Definition load_allowed (load_mut : mutability) (mut : cell_mutability)
    : bool :=
  match load_mut, mut with
  | Mutable, _ | (Immutable | Immutable_unique), Cell_immutable_unique => true
  | (Immutable | Immutable_unique), Cell_mutable => false
  end.

(* A unary primitive of FlambdaPrimitive.v applied to a location [l]
   bound to the cell [c]. Of a block, a [Block_load] reads the field as it
   is now, where [load_allowed] permits; [Get_tag] is the tag of the cell;
   [Is_int] and [Is_null] answer false. Of an array, [Array_length] is
   FlambdaPrimitiveSpec.array_length_of of the elements, whatever the kind
   it carries; [Is_null], and [Is_int] without [variant_only], answer
   false. Of either, [Opaque_identity] at kind [Value] is the location.
   Every other case has no value. With [variant_only], [Is_int] has none on
   an array, which is no variant: Simplify makes it [Invalid] there
   ([Provers.prove_is_int_generic_value]), as on a closure, a boxed number
   or a string (FlambdaPrimitiveSpec.eval_is_int). *)
(* CR mshinwell: a [Block_load] marked [Immutable] has no value on a
   block made [Mutable]. Simplify takes a field so read never to change
   afterwards (it records the field in the type of the block and shares
   later loads), and nothing checks that (C4-2, R2-20). This first
   stage excludes more than that assumption does: every record with
   both mutable and immutable fields, from the first read of an
   immutable field.
   Two things that the front end makes are outside the model by ruling,
   at every stage:
   - the blocks that tail-modulo-cons builds (lambda/tmc.ml:
     placeholders made [Mutable], filled by stores at a computed field
     marked [Heap_initialization], which come as [Array_set]s on the
     block; the blocks may then be read with immutable loads; R2-18):
     "we can ignore TMC for now
     b/c ... the pass produces broken Lambda code, that needs fixing in
     the prod compiler". The conversion refuses these stores in a term
     read from the text that the compiler prints, which writes their
     mark (the note on [Block_set] above [exec_heap_primitive]): a
     unit that has one is not checked. In a text that does not write
     the mark they are read as assignments and converted, and a run
     that comes to one is undefined, an [Array_set] on a block having
     no value; where the run of the term before comes to one, the test
     tool says that it is undefined, and the validation says nothing
     of that run;
   - [Duplicate_block] followed by stores, which is the copy of a large
     record for [{ r with ... }] (lambda/translcore.ml,
     [transl_record]; miscompiled today, C4-4): "I think we can not
     model Pduprecord for the moment, it is broken as you say and is
     being fixed in prod". The conversion refuses [Duplicate_block].
   Decision 4 of requests/C4-heap.md. *)
Definition exec_unary_on_cell (p : unary_primitive) (l : location) (c : cell)
    : option value :=
  match c with
  | Cell_block mut tag fields =>
    match p with
    | Block_load kind load_mut field =>
      if load_allowed load_mut mut
      then load_field kind field tag fields
      else None
    | Get_tag => Some (Value_const (Naked_immediate tag))
    | Is_int _ | Is_null => Some (naked_bool false)
    | Opaque_identity kind =>
      if kind_eqb kind Value then Some (Value_location l) else None
    | _ => None
    end
  | Cell_array _ elements =>
    match p with
    | Array_length _ => array_length_of elements
    | Is_int false | Is_null => Some (naked_bool false)
    | Opaque_identity kind =>
      if kind_eqb kind Value then Some (Value_location l) else None
    | _ => None
    end
  end.

(* A binary primitive of FlambdaPrimitive.v whose first argument is a
   location [l] bound to the cell [c]. Only [Array_load] of an array has a
   value: the element at the index as it is now
   (FlambdaPrimitiveSpec.array_loaded), where the load is marked [Mutable],
   since an array that is a cell is mutable ([load_allowed]). [Phys_equal]
   with a location is handled by [exec_bound_prim]. *)
(* CR mshinwell: An [Array_load] marked [Immutable] has no value on an
   array that has an identity, as a [Block_load] so marked has none on
   a block made [Mutable] (the CR before [exec_unary_on_cell]). The
   front end makes one for the reads of an immutable array ([iarray]),
   and such an array may be a mutable array seen as immutable
   ([%array_to_iarray], which is the identity): the model refuses
   that program. Whether the reads of an array so frozen are stable is
   the question that decision 4 of requests/C4-heap.md asks of the
   fields of blocks. Decision D49. *)
Definition exec_binary_on_cell (p : binary_primitive) (l : location)
    (c : cell) (v2 : value) : option value :=
  match c, p with
  | Cell_array _ elements, Array_load _ load_kind load_mut =>
    if load_allowed load_mut Cell_mutable
    then array_loaded load_kind elements v2
    else None
  | _, _ => None
  end.

(* An argument that a primitive may be given: anything but a symbol or a
   location that is bound to nothing. *)
Definition argument_bound (statics : static_env) (h : heap) (v : value)
    : bool :=
  match v with
  | Value_symbol s => is_bound s (static_values statics)
  | Value_location l => is_bound l h
  | _ => true
  end.

(* What a primitive does to arguments that are bound. A primitive of the
   heap is [exec_heap_primitive]. A unary primitive of a location reads its
   cell. [Phys_equal] with a location among its arguments is
   [eval_phys_equal_location], which reads no cell; another binary
   primitive whose first argument is a location reads its cell. Any other
   primitive is FlambdaPrimitiveSpec.eval_prim, and leaves the heap as it
   is. *)
Definition exec_bound_prim (statics : static_env) (h : heap) (p : prim)
    (vs : list value) : option (value * heap) :=
  match p, vs with
  | Heap p, vs => exec_heap_primitive statics h p vs
  | Unary p, [Value_location l] =>
    let* c := lookup l h in
    let* v := exec_unary_on_cell p l c in
    Some (v, h)
  | Binary (Phys_equal op), [v1; v2] =>
    if is_location v1 || is_location v2
    then
      let* same := eval_phys_equal_location statics v1 v2 in
      Some
        (naked_bool
           match op with
           | Phys_eq => same
           | Phys_neq => negb same
           end,
         h)
    else
      let* v := eval_prim statics p vs in
      Some (v, h)
  | Binary p, [Value_location l; v2] =>
    let* c := lookup l h in
    let* v := exec_binary_on_cell p l c v2 in
    Some (v, h)
  | _, _ =>
    let* v := eval_prim statics p vs in
    Some (v, h)
  end.

(* What a primitive does. It has no value when one of its arguments is a
   symbol or a location that is bound to nothing, whether or not the
   primitive would read what the name is bound to: any operation on such a
   name is undefined, as for symbols. So no allocation or write takes such
   a name, and [Phys_equal] does not compare a location that dangles. *)
Definition exec_prim (statics : static_env) (h : heap) (p : prim)
    (vs : list value) : option (value * heap) :=
  if forallb (argument_bound statics h) vs
  then exec_bound_prim statics h p vs
  else None.
