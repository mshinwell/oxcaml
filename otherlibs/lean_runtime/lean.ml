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

module Nat = struct
  type t = Lean_nat.nat

  let of_int n =
    if n < 0 then invalid_arg "Lean.Nat.of_int" else Lean_nat.nat_of_int n

  let to_int_opt = Lean_nat.to_int_opt

  let to_int n =
    match to_int_opt n with
    | Some n -> n
    | None -> failwith "Lean.Nat.to_int"

  let to_string = Lean_nat.nat_to_decimal

  let of_string = Lean_nat.nat_of_decimal
end

module Int = struct
  type t = Lean_nat.lean_int

  let of_int = Lean_nat.int_of_int

  let to_int_opt = Lean_nat.to_int_opt

  let to_int n =
    match to_int_opt n with
    | Some n -> n
    | None -> failwith "Lean.Int.to_int"

  let to_string = Lean_nat.int_to_decimal

  let of_string = Lean_nat.int_of_decimal
end

module Char = struct
  type t = Uchar.t
end

(* A Lean array is a block with tag zero, whatever its elements are: it is
   never a flat float array. *)
module Array = struct
  type 'a t = Obj.t

  let length (a : 'a t) = Obj.size a

  let get (a : 'a t) i : 'a =
    if i < 0 || i >= Obj.size a
    then invalid_arg "Lean.Array.get"
    else Obj.obj (Obj.field a i)

  let of_list (l : 'a list) : 'a t =
    let a = Obj.new_block 0 (List.length l) in
    List.iteri (fun i x -> Obj.set_field a i (Obj.repr x)) l;
    a

  let to_list (a : 'a t) : 'a list = List.init (length a) (get a)
end

module Byte_array = struct
  type t = bytes
end

module Float_array = struct
  type t = floatarray
end

module Thunk = struct
  type 'a t = Obj.t
end

module Task = struct
  type 'a t = Obj.t
end
