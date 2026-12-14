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

(* Natural numbers and integers for the Lean runtime: see [lean_runtime.ml],
   which includes this module, for the conventions.

   A [Nat] is a non-negative immediate integer; an [Int] is an immediate
   integer. Bignums are not supported yet. *)

external untag : int -> int# = "%untag_int"

type nat = int

type lean_int = int

let[@inline] of_bool b = untag (Bool.to_int b)

let overflow () = failwith "Lean runtime: bignums are not supported yet"

(* Natural numbers *)

let[@inline] lean_nat_add (a : nat) (b : nat) : nat =
  let r = a + b in
  if r < 0 then overflow () else r

let[@inline] lean_nat_sub (a : nat) (b : nat) : nat = if a < b then 0 else a - b

let lean_nat_mul (a : nat) (b : nat) : nat =
  if a = 0 || b = 0
  then 0
  else
    let r = a * b in
    if r / b <> a || r < 0 then overflow () else r

let[@inline] lean_nat_div (a : nat) (b : nat) : nat = if b = 0 then 0 else a / b

let[@inline] lean_nat_mod (a : nat) (b : nat) : nat =
  if b = 0 then a else a mod b

let rec lean_nat_pow (a : nat) (b : nat) : nat =
  if b = 0
  then 1
  else
    let h = lean_nat_pow a (b / 2) in
    let h2 = lean_nat_mul h h in
    if b land 1 = 1 then lean_nat_mul h2 a else h2

let[@inline] lean_nat_dec_eq (a : nat) (b : nat) = of_bool (a = b)

let[@inline] lean_nat_dec_lt (a : nat) (b : nat) = of_bool (a < b)

let[@inline] lean_nat_dec_le (a : nat) (b : nat) = of_bool (a <= b)

let[@inline] lean_nat_shiftr (a : nat) (b : nat) : nat =
  if b >= 63 then 0 else a lsr b

let lean_nat_big_to_decimal (n : nat) = string_of_int n

let lean_system_platform_nbits () : nat = 64

let lean_obj_tag_nat (x : Obj.t) : nat =
  if Obj.is_int x then (Obj.obj x : int) else Obj.tag x

(* Integers *)

let[@inline] lean_nat_to_int (n : nat) : lean_int = n

let[@inline] lean_nat_abs (n : lean_int) : nat = abs n

let[@inline] lean_int_neg (n : lean_int) : lean_int = -n

let[@inline] lean_int_add (a : lean_int) (b : lean_int) : lean_int = a + b

let[@inline] lean_int_mul (a : lean_int) (b : lean_int) : lean_int = a * b

let[@inline] lean_int_dec_lt (a : lean_int) (b : lean_int) = of_bool (a < b)
