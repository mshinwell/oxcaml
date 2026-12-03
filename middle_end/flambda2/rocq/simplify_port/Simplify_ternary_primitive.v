(**************************************************************************)
(*                                                                        *)
(*                                 OCaml                                  *)
(*                                                                        *)
(*                       Pierre Chambart, OCamlPro                        *)
(*           Mark Shinwell and Leo White, Jane Street Europe              *)
(*                                                                        *)
(*   Copyright 2013--2019 OCamlPro SAS                                    *)
(*   Copyright 2014--2019 Jane Street Group LLC                           *)
(*                                                                        *)
(*   All rights reserved.  This file is distributed under the terms of    *)
(*   the GNU Lesser General Public License version 2.1, with the          *)
(*   special exception on linking described in the file LICENSE.          *)
(*                                                                        *)
(**************************************************************************)

(* This file follows middle_end/flambda2/simplify/simplify_ternary_primitive.ml
   (Git blob 397a8bc3878483f88ea4b894842d2f6ce4556d86), under the compiler's
   names; the numbers in the comments are the lines of that file. tools/portgen
   wrote it from the compiler's typed tree of that file. The Rocq-specific
   forms (the monad, introduced temporaries [tmpN], positional application and
   explicit fuel) are translation conventions specified by GUIDE.md; the
   translated definitions and their control flow still follow that file. A
   comment PORT-GAP stands at each place where the text departs from that file.
   No comment of that file is copied but the notice above. No proof. *)

From SimplifyPort Require Import Port_monad.
From SimplifyPort.decl Require Import Simplify_import.
From SimplifyPort.decl Require Bound_var Debuginfo Flambda2_types
  Flambda_primitive Or_bottom Simple Simplify_common Target_ocaml_int.
(* CONSTRUCTORS-WITHOUT-MODULE: Flambda_primitive.t Or_bottom.t *)
Local Open Scope string_scope.
Local Open Scope Z_scope.

(* 17 *)
(*OCAML
open! Simplify_import
OCAML*)

(* 19-63 *)
Definition simplify_array_set {A A1 : Type} (array_kind : P.Array_kind.t)
    (array_set_kind : P.Array_set_kind.t) (dacc : DA.t)
    (original_term : Named.t) (dbg : Debuginfo.t) (array : Simple.t)
    (array_ty : Flambda2_types.t) (index : Simple.t) (_ : A)
    (new_value : Simple.t) (_ : A1) (result_var : Bound_var.t) : M SPR.t :=
  let& orig_array_kind := array_kind in
  let* array_kind :=
    Simplify_common.specialise_array_kind dacc array_kind array_ty
  in
  match array_kind with
  | Or_bottom.Bottom => SPR.create_invalid dacc
  | Or_bottom.Ok array_kind =>
    let! tmp1 :=
      match array_kind with
      | Flambda_primitive.Array_kind.Immediates
      | Flambda_primitive.Array_kind.Gc_ignorable_values =>
        ret tt
      | Flambda_primitive.Array_kind.Values =>
        match array_set_kind with
        | Flambda_primitive.Array_set_kind.Values _ => ret tt
        | Flambda_primitive.Array_set_kind.Immediates
        | Flambda_primitive.Array_set_kind.Gc_ignorable_values
        | Flambda_primitive.Array_set_kind.Naked_floats
        | Flambda_primitive.Array_set_kind.Naked_float32s
        | Flambda_primitive.Array_set_kind.Naked_ints
        | Flambda_primitive.Array_set_kind.Naked_int8s
        | Flambda_primitive.Array_set_kind.Naked_int16s
        | Flambda_primitive.Array_set_kind.Naked_int32s
        | Flambda_primitive.Array_set_kind.Naked_int64s
        | Flambda_primitive.Array_set_kind.Naked_nativeints
        | Flambda_primitive.Array_set_kind.Naked_vec128s
        | Flambda_primitive.Array_set_kind.Naked_vec256s
        | Flambda_primitive.Array_set_kind.Naked_vec512s
        | Flambda_primitive.Array_set_kind.Naked_masks =>
          fatal_errorf8
            "Didn't expect array specialisation to yield array kind %a from array set kind %a (original array kind %a):@ %a"
            P.Array_kind.print array_kind P.Array_set_kind.print array_set_kind
            P.Array_kind.print orig_array_kind Named.print original_term
        end
      | Flambda_primitive.Array_kind.Naked_floats
      | Flambda_primitive.Array_kind.Naked_float32s
      | Flambda_primitive.Array_kind.Naked_ints
      | Flambda_primitive.Array_kind.Naked_int8s
      | Flambda_primitive.Array_kind.Naked_int16s
      | Flambda_primitive.Array_kind.Naked_int32s
      | Flambda_primitive.Array_kind.Naked_int64s
      | Flambda_primitive.Array_kind.Naked_nativeints
      | Flambda_primitive.Array_kind.Naked_vec128s
      | Flambda_primitive.Array_kind.Naked_vec256s
      | Flambda_primitive.Array_kind.Naked_vec512s
      | Flambda_primitive.Array_kind.Naked_masks
      | Flambda_primitive.Array_kind.Unboxed_product _ =>
        ret tt
      end
    in
    match tmp1 with
    | tt =>
      let* named :=
        Named.create_prim
          (P.Ternary (P.Array_set array_kind array_set_kind) array index
             new_value)
          dbg
      in
      let* machine_width :=
        let! tmp2 := DA.denv dacc in
        DE.machine_width tmp2
      in
      let* unit_ty :=
        let! tmp2 := Target_ocaml_int.zero machine_width in
        Flambda2_types.this_tagged_immediate tmp2
      in
      let* dacc := DA.add_variable dacc result_var unit_ty in
      SPR.create named false dacc
    end
  end.

(* 65-68 *)
Definition simplify_bytes_or_bigstring_set {A A1 A2 A3 A4 A5 A6 A7 A8 : Type}
    (_bytes_like_value : A) (_string_accessor_width : A1) (dacc : DA.t)
    (original_term : Named.t) (_dbg : A2) (_ : A3) (_ : A4) (_ : A5) (_ : A6)
    (_ : A7) (_ : A8) (result_var : Bound_var.t) : M SPR.t :=
  SPR.create_unit dacc result_var original_term.

(* 70-73 *)
Definition simplify_bigarray_set {A A1 A2 A3 A4 A5 A6 A7 A8 A9 : Type} (_ : A)
    (_bigarray_kind : A1) (_bigarray_layout : A2) (dacc : DA.t)
    (original_term : Named.t) (_dbg : A3) (_ : A4) (_ : A5) (_ : A6) (_ : A7)
    (_ : A8) (_ : A9) (result_var : Bound_var.t) : M SPR.t :=
  SPR.create_unit dacc result_var original_term.

(* 75-80 *)
Definition simplify_atomic_int_arith {A A1 A2 A3 A4 A5 A6 : Type}
    (_op : P.int_atomic_op) (original_prim : P.t) (dacc : DA.t)
    (original_term : Named.t) (_dbg : A) (_ : A1) (_ : A2) (_ : A3) (_ : A4)
    (_ : A5) (_ : A6) (result_var : Bound_var.t) : M SPR.t :=
  let! tmp1 := P.result_kind' original_prim in
  SPR.create_unknown dacc result_var tmp1 original_term.

(* 82-86 *)
Definition simplify_atomic_set {A A1 A2 A3 A4 A5 A6 : Type}
    (original_prim : P.t) (dacc : DA.t) (original_term : Named.t) (_dbg : A)
    (_ : A1) (_ : A2) (_ : A3) (_ : A4) (_ : A5) (_ : A6)
    (result_var : Bound_var.t) : M SPR.t :=
  let! tmp1 := P.result_kind' original_prim in
  SPR.create_unknown dacc result_var tmp1 original_term.

(* 88-92 *)
Definition simplify_atomic_exchange {A A1 A2 A3 A4 A5 A6 : Type}
    (original_prim : P.t) (dacc : DA.t) (original_term : Named.t) (_dbg : A)
    (_ : A1) (_ : A2) (_ : A3) (_ : A4) (_ : A5) (_ : A6)
    (result_var : Bound_var.t) : M SPR.t :=
  let! tmp1 := P.result_kind' original_prim in
  SPR.create_unknown dacc result_var tmp1 original_term.

(* 94-98 *)
Definition simplify_write_offset {A A1 A2 A3 A4 A5 A6 : Type}
    (original_prim : P.t) (dacc : DA.t) (original_term : Named.t) (_dbg : A)
    (_ : A1) (_ : A2) (_ : A3) (_ : A4) (_ : A5) (_ : A6)
    (result_var : Bound_var.t) : M SPR.t :=
  let! tmp1 := P.result_kind' original_prim in
  SPR.create_unknown dacc result_var tmp1 original_term.

(* 100-116 *)
Definition simplify_ternary_primitive {A A1 : Type} (dacc : DA.t)
    (original_prim : P.t) (prim : P.ternary_primitive) (arg1 : Simple.t)
    (arg1_ty : Flambda2_types.t) (arg2 : Simple.t) (arg2_ty : A)
    (arg3 : Simple.t) (arg3_ty : A1) (dbg : Debuginfo.t)
    (result_var : Bound_var.t) : M SPR.t :=
  let* original_term := Named.create_prim original_prim dbg in
  let& simplifier :=
    match prim with
    | P.Array_set array_kind width => simplify_array_set array_kind width
    | P.Bytes_or_bigstring_set bytes_like_value string_accessor_width =>
      simplify_bytes_or_bigstring_set bytes_like_value string_accessor_width
    | P.Bigarray_set num_dimensions bigarray_kind bigarray_layout =>
      simplify_bigarray_set num_dimensions bigarray_kind bigarray_layout
    | P.Atomic_int_arith _ op => simplify_atomic_int_arith op original_prim
    | P.Atomic_set _ _ _ => simplify_atomic_set original_prim
    | P.Atomic_exchange _ _ _ => simplify_atomic_exchange original_prim
    | P.Write_offset _ _ _ => simplify_write_offset original_prim
    end
  in
  simplifier dacc original_term dbg arg1 arg1_ty arg2 arg2_ty arg3 arg3_ty
    result_var.
