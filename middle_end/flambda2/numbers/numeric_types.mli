(**************************************************************************)
(*                                                                        *)
(*                                 OCaml                                  *)
(*                                                                        *)
(*                       Pierre Chambart, OCamlPro                        *)
(*           Mark Shinwell and Leo White, Jane Street Europe              *)
(*                                                                        *)
(*   Copyright 2013--2016 OCamlPro SAS                                    *)
(*   Copyright 2014--2016 Jane Street Group LLC                           *)
(*                                                                        *)
(*   All rights reserved.  This file is distributed under the terms of    *)
(*   the GNU Lesser General Public License version 2.1, with the          *)
(*   special exception on linking described in the file LICENSE.          *)
(*                                                                        *)
(**************************************************************************)

(** Modules about numbers, some of which satisfy {!Container_types.S}.

    {b Warning:} this module is unstable and part of
    {{!Compiler_libs}compiler-libs}. *)

module Int : sig
  include Container_types.S_plus_stdlib with type t = int

  (** [zero_to_n n] is the set of numbers \{0, ..., n\} (inclusive). *)
  val zero_to_n : int -> Set.t

  val to_string : int -> string
end

module Int8 : sig
  type t = private int

  val zero : t

  val one : t

  val of_int : int -> t

  val of_int_exn : int -> t

  val of_int64_exn : Int64.t -> t

  val to_int : t -> int

  val unsigned_to_int : t -> int

  val to_float : t -> float

  val of_float : float -> t

  include Container_types.S with type t := t
end

module Int16 : sig
  type t = private int

  val zero : t

  val one : t

  val of_int : int -> t

  val of_int_exn : int -> t

  val of_int64_exn : Int64.t -> t

  val to_int : t -> int

  val unsigned_to_int : t -> int

  val to_float : t -> float

  val of_float : float -> t

  include Container_types.S with type t := t
end

module Int32 : sig
  val zero : int32

  val one : int32

  val minus_one : int32

  val neg : int32 -> int32

  val add : int32 -> int32 -> int32

  val sub : int32 -> int32 -> int32

  val mul : int32 -> int32 -> int32

  val div : int32 -> int32 -> int32

  val unsigned_div : int32 -> int32 -> int32

  val rem : int32 -> int32 -> int32

  val unsigned_rem : int32 -> int32 -> int32

  val succ : int32 -> int32

  val pred : int32 -> int32

  val abs : int32 -> int32

  val max_int : int32

  val min_int : int32

  val logand : int32 -> int32 -> int32

  val logor : int32 -> int32 -> int32

  val logxor : int32 -> int32 -> int32

  val lognot : int32 -> int32

  val shift_left : int32 -> int -> int32

  val shift_right : int32 -> int -> int32

  val shift_right_logical : int32 -> int -> int32

  val of_int : int -> int32

  val to_int : int32 -> int

  val unsigned_to_int : int32 -> int option

  val of_float : float -> int32

  val to_float : int32 -> float

  val of_string : string -> int32

  val of_string_opt : string -> int32 option

  val to_string : int32 -> string

  val bits_of_float : float -> int32

  val float_of_bits : int32 -> float

  type t = int32

  val unsigned_compare : t -> t -> int

  val min : t -> t -> t

  val max : t -> t -> t

  val seeded_hash : int -> t -> int

  include Container_types.S with type t := Int32.t

  val swap_byte_endianness : t -> t

  module Pair : Container_types.S with type t = t * t

  val cross_product : Set.t -> Set.t -> Pair.Set.t
end

module Int64 : sig
  val zero : int64

  val one : int64

  val minus_one : int64

  val neg : int64 -> int64

  val add : int64 -> int64 -> int64

  val sub : int64 -> int64 -> int64

  val mul : int64 -> int64 -> int64

  val div : int64 -> int64 -> int64

  val unsigned_div : int64 -> int64 -> int64

  val rem : int64 -> int64 -> int64

  val unsigned_rem : int64 -> int64 -> int64

  val succ : int64 -> int64

  val pred : int64 -> int64

  val abs : int64 -> int64

  val max_int : int64

  val min_int : int64

  val logand : int64 -> int64 -> int64

  val logor : int64 -> int64 -> int64

  val logxor : int64 -> int64 -> int64

  val lognot : int64 -> int64

  val shift_left : int64 -> int -> int64

  val shift_right : int64 -> int -> int64

  val shift_right_logical : int64 -> int -> int64

  val of_int : int -> int64

  val to_int : int64 -> int

  val unsigned_to_int : int64 -> int option

  val of_float : float -> int64

  val to_float : int64 -> float

  val of_int32 : int32 -> int64

  val to_int32 : int64 -> int32

  val of_nativeint : nativeint -> int64

  val to_nativeint : int64 -> nativeint

  val of_string : string -> int64

  val of_string_opt : string -> int64 option

  val to_string : int64 -> string

  val bits_of_float : float -> int64

  val float_of_bits : int64 -> float

  type t = int64

  val unsigned_compare : t -> t -> int

  val min : t -> t -> t

  val max : t -> t -> t

  val seeded_hash : int -> t -> int

  include Container_types.S with type t := Int64.t

  val swap_byte_endianness : t -> t

  module Pair : Container_types.S with type t = t * t

  val cross_product : Set.t -> Set.t -> Pair.Set.t
end

module type IEEE_semantics = sig
  type t

  val add : t -> t -> t

  val sub : t -> t -> t

  val mul : t -> t -> t

  val div : t -> t -> t

  val mod_ : t -> t -> t

  val neg : t -> t

  val abs : t -> t

  val compare : t -> t -> int

  val equal : t -> t -> bool
end

module type Float_by_bit_pattern = sig
  (** Floating point numbers whose comparison and equality relations are the
      usual [Int64/Int32] relations on the bit patterns of the floats. This in
      particular means that different representations of NaN will be
      distinguished, as will the two signed zeros.

      Never use [Stdlib.compare] on values of type [t]. Use either [compare]
      (comparison on bit patterns) or [IEEE_semantics.compare] depending on
      which semantics you want. Likewise for equality. *)

  type bits

  include Container_types.S

  (* Be careful when writing things like [create (Int64.to_float i)], as this is
     a double-rounding bug in the float32 case. *)
  val create : float -> t

  val of_bits : bits -> t

  val to_bits : t -> bits

  val of_int64 : int64 -> t

  val of_string : string -> t

  val to_float : t -> float

  val one : t

  val zero : t

  val minus_one : t

  val is_either_zero : t -> bool

  val is_any_nan : t -> bool

  module IEEE_semantics : IEEE_semantics with type t = t

  module Pair : Container_types.S with type t = t * t

  val cross_product : Set.t -> Set.t -> Pair.Set.t
end

module Float_by_bit_pattern : Float_by_bit_pattern with type bits = int64

module Float32_by_bit_pattern : Float_by_bit_pattern with type bits = int32
