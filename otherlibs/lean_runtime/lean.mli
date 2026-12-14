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

(** Types of Lean values, for OxCaml code that uses modules compiled from
    Lean. *)

(** Natural numbers. *)
module Nat : sig
  type t

  (** Raises [Invalid_argument] on a negative number. *)
  val of_int : int -> t

  (** [None] if the number does not fit. *)
  val to_int_opt : t -> int option

  (** Raises [Failure] if the number does not fit. *)
  val to_int : t -> int

  (** In decimal. *)
  val to_string : t -> string

  (** [None] unless the string is a non-empty sequence of decimal digits. *)
  val of_string : string -> t option
end

(** Integers. *)
module Int : sig
  type t

  val of_int : int -> t

  (** [None] if the number does not fit. *)
  val to_int_opt : t -> int option

  (** Raises [Failure] if the number does not fit. *)
  val to_int : t -> int

  (** In decimal. *)
  val to_string : t -> string

  (** [None] unless the string is a non-empty sequence of decimal digits,
      possibly after a minus sign. *)
  val of_string : string -> t option
end

(** Unicode scalar values. *)
module Char : sig
  type t = Uchar.t
end

(** Immutable arrays. *)
module Array : sig
  type 'a t

  val length : 'a t -> int

  (** Raises [Invalid_argument] if the index is out of bounds. *)
  val get : 'a t -> int -> 'a

  val of_list : 'a list -> 'a t

  val to_list : 'a t -> 'a list
end

module Byte_array : sig
  type t
end

module Float_array : sig
  type t
end

module Thunk : sig
  type 'a t
end

module Task : sig
  type 'a t
end
