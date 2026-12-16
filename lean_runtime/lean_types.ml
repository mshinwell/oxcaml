(******************************************************************************
 *                                   OxCaml                                   *
 *                                Jane Street                                 *
 * -------------------------------------------------------------------------- *
 *                             Apache License 2.0                             *
 *                                                                            *
 * Copyright (c) 2026 Jane Street Group LLC                                   *
 * opensource-contacts@janestreet.com                                         *
 *                                                                            *
 * Parts of this file are derived from Lean 4, which is                       *
 * Copyright (c) Microsoft Corporation, Lean FRO, LLC, Amazon.com, Inc. or    *
 * its affiliates, and other contributors, and is released under the Apache   *
 * License, Version 2.0. Those parts have been modified.                      *
 *                                                                            *
 * Licensed under the Apache License, Version 2.0 (the "License"); you may    *
 * not use this file except in compliance with the License. You may obtain a  *
 * copy of the License in the file LICENSE in this directory, or at           *
 *                                                                            *
 *     http://www.apache.org/licenses/LICENSE-2.0                             *
 *                                                                            *
 * Unless required by applicable law or agreed to in writing, software        *
 * distributed under the License is distributed on an "AS IS" BASIS, WITHOUT  *
 * WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the   *
 * License for the specific language governing permissions and limitations    *
 * under the License.                                                         *
 ******************************************************************************)

module Nat = struct
  type t = Lean_nat.nat

  let of_int n =
    if n < 0 then invalid_arg "Lean_types.Nat.of_int" else Lean_nat.nat_of_int n

  let to_int_opt = Lean_nat.to_int_opt

  let to_int n =
    match to_int_opt n with
    | Some n -> n
    | None -> failwith "Lean_types.Nat.to_int"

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
    | None -> failwith "Lean_types.Int.to_int"

  let to_string = Lean_nat.int_to_decimal

  let of_string = Lean_nat.int_of_decimal
end

module Char = struct
  type t = Uchar.t
end

(* A Lean array is a block with tag zero, whatever its elements are: it is never
   a flat float array. *)
module Array = struct
  type 'a t = Lean_array.t

  let length = Lean_array.size

  let get (a : 'a t) i : 'a =
    if i < 0 || i >= Lean_array.size a
    then invalid_arg "Lean_types.Array.get"
    else Obj.obj (Lean_array.get a i)

  let of_list (l : 'a list) : 'a t = Lean_array.of_list (List.map Obj.repr l)

  let to_list (a : 'a t) : 'a list = List.map Obj.obj (Lean_array.to_list a)
end

module Byte_array = struct
  type t = Lean_sarray.Byte_array.t
end

module Float_array = struct
  type t = Lean_sarray.Float_array.t
end

module Thunk = struct
  type 'a t = Obj.t
end

module Task = struct
  type 'a t = Obj.t
end

module Program = struct
  let start () =
    Lean_runtime.lean_io_mark_end_initialization ();
    Lean_runtime.lean_init_task_manager ()
end
