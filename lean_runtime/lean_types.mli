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

(** Types of Lean values, for OxCaml code that uses modules compiled from Lean.
*)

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

(** What a program does once, before it calls the [main] of a Lean module. *)
module Program : sig
  (** To be called when the modules of the program have been initialised.
      From then on Lean code sees that initialisation is over (which Lean's
      [IO.initializing] reports), and tasks run in parallel on other domains
      instead of where they are created. *)
  val start : unit -> unit
end
