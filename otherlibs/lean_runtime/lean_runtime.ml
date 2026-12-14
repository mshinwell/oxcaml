(******************************************************************************
 *                                  OxCaml                                    *
 *                                Jane Street                                 *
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

(* The Lean runtime, for Lean code compiled by OxCaml.

   Each function here implements the Lean runtime function of the same name
   (see Lean's [lean.h]), with OxCaml values in place of Lean objects. The
   compiler finds them by name, so their types must agree with the
   corresponding [@[extern]] declarations in Lean:

   - boxed Lean values are OxCaml values;

   - [UInt8], [UInt16], [UInt32], [Bool] and [Char] are [int#];

   - [UInt64] is [int64_u], [USize] is [nativeint_u], [Float] is [float#] and
     [Float32] is [float32_u];

   - erased and [Void] parameters are absent; a function left with no
     parameters takes [unit].

   Representations: for [Nat] and [Int] see [lean_nat.ml]; a [String] is an
   OxCaml string; an [Array] is an OxCaml
   block with tag zero (never a flat float array). *)

external tag : int# -> int = "%tag_int"

external box_nativeint : nativeint_u -> nativeint = "%box_nativeint"

external unbox_nativeint : nativeint -> nativeint_u = "%unbox_nativeint"

include Lean_nat
include Lean_io

type 'a lean_array = Obj.t

(* Fixed-width integers *)

let[@inline] lean_usize_of_nat (n : nat) =
  unbox_nativeint (Nativeint.of_int n)

let lean_string_of_usize n =
  Printf.sprintf "%nu" (box_nativeint n)

(* Strings *)

let[@inline] lean_string_append (a : string) (b : string) = a ^ b

let lean_string_push (s : string) c =
  let buf = Buffer.create (String.length s + 4) in
  Buffer.add_string buf s;
  Buffer.add_utf_8_uchar buf (Uchar.unsafe_of_int (tag c));
  Buffer.contents buf

(* Arrays *)

let[@inline] lean_array_get_size (a : 'a lean_array) : nat = Obj.size a

let[@inline] lean_array_fget (a : 'a lean_array) (i : nat) : 'a =
  Obj.obj (Obj.field a i)

let lean_array_mk (l : 'a list) : 'a lean_array =
  let a = Obj.new_block 0 (List.length l) in
  List.iteri (fun i x -> Obj.set_field a i (Obj.repr x)) l;
  a
