(**************************************************************************)
(*                                                                        *)
(*                                 OCaml                                  *)
(*                                                                        *)
(*             Xavier Leroy, projet Cristal, INRIA Rocquencourt           *)
(*                                                                        *)
(*   Copyright 1996 Institut National de Recherche en Informatique et     *)
(*     en Automatique.                                                    *)
(*                                                                        *)
(*   All rights reserved.  This file is distributed under the terms of    *)
(*   the GNU Lesser General Public License version 2.1, with the          *)
(*   special exception on linking described in the file LICENSE.          *)
(*                                                                        *)
(**************************************************************************)

(* GENERATED, not written by hand: the declarations of what the port of
   Simplify uses of the standard library's module [Stdlib]. Its names and
   types are read from the compiled interface of that module in the
   standard library of the OCaml that built the compiler, not from this
   tree's stdlib/ (PROVENANCE.md, last section): the compiled interface
   that the files of the build import by the MD5 digest
   7929b5bb5d2fa07f48d01c4c8b801d6e. The header above is that of this
   tree's file of the same name,
   stdlib/stdlib.mli
   (Git blob 71551f2d4c10d4b7c9b49d3cb6dd64c0fbe4fd3f). Made by tools/declgen
   (see decl/README.md): a change is made there, not here. *)

From SimplifyPort Require Import Port_monad.

(* the type [char] that OCaml defines before any module *)
Parameter char : Type.
Extract Inlined Constant char => "char".
(* the type [float] that OCaml defines before any module *)
Parameter float_ : Type.
Extract Inlined Constant float_ => "float".
(* the type [int32] that OCaml defines before any module *)
Parameter int32 : Type.
Extract Inlined Constant int32 => "int32".
(* the type [int64] that OCaml defines before any module *)
Parameter int64 : Type.
Extract Inlined Constant int64 => "int64".
(* raise: in the kit (Port_monad.v). *)
(* NOT DECLARED: raise_notrace: the kit has raise and not raise_notrace. *)
(* stdlib/stdlib.mli  val invalid_arg : string -> 'a *)
Parameter invalid_arg : forall {A : Type}, string -> M A.
Extract Inlined Constant invalid_arg => "Stdlib.invalid_arg".
(* _none_  exception Invalid_argument *)
Parameter Invalid_argument : exception string.
Extract Inlined Constant Invalid_argument => "((fun x__1 -> Stdlib.Invalid_argument x__1), (function Stdlib.Invalid_argument x__1 -> Some x__1 | _ -> None))".
(* Not_found: in the kit (Port_monad.v). *)
(* NOT DECLARED: ( = ): an operator of Stdlib: the kit and Rocq have their own. *)
(* NOT DECLARED: ( <> ): an operator of Stdlib: the kit and Rocq have their own. *)
(* NOT DECLARED: ( < ): an operator of Stdlib: the kit and Rocq have their own. *)
(* NOT DECLARED: ( > ): an operator of Stdlib: the kit and Rocq have their own. *)
(* NOT DECLARED: ( <= ): an operator of Stdlib: the kit and Rocq have their own. *)
(* NOT DECLARED: ( >= ): an operator of Stdlib: the kit and Rocq have their own. *)
(* max: in the kit (Port_monad.v). *)
(* NOT DECLARED: ( == ): an operator of Stdlib: the kit and Rocq have their own. *)
(* NOT DECLARED: ( != ): an operator of Stdlib: the kit and Rocq have their own. *)
(* not: in the kit (Port_monad.v). *)
(* NOT DECLARED: ( && ): an operator of Stdlib: the kit and Rocq have their own. *)
(* NOT DECLARED: ( || ): an operator of Stdlib: the kit and Rocq have their own. *)
(* stdlib/stdlib.mli  val __LOC__ : string *)
Parameter __LOC__ : string.
Extract Inlined Constant __LOC__ => "Stdlib.__LOC__".
(* NOT DECLARED: ( |> ): an operator of Stdlib: the kit and Rocq have their own. *)
(* NOT DECLARED: ( ~- ): an operator of Stdlib: the kit and Rocq have their own. *)
(* succ: in the kit (Port_monad.v). *)
(* NOT DECLARED: ( + ): an operator of Stdlib: the kit and Rocq have their own. *)
(* NOT DECLARED: ( - ): an operator of Stdlib: the kit and Rocq have their own. *)
(* NOT DECLARED: ( / ): an operator of Stdlib: the kit and Rocq have their own. *)
(* stdlib/stdlib.mli  val mod : int -> int -> int *)
Parameter mod_ : int -> int -> M int.
Extract Inlined Constant mod_ => "Stdlib.( mod )".
(* stdlib/stdlib.mli  val max_int : int *)
Parameter max_int : int.
Extract Inlined Constant max_int => "Stdlib.max_int".
(* stdlib/stdlib.mli  val land : int -> int -> int *)
Parameter land : int -> int -> M int.
Extract Inlined Constant land => "Stdlib.( land )".
(* stdlib/stdlib.mli  val lor : int -> int -> int *)
Parameter lor : int -> int -> M int.
Extract Inlined Constant lor => "Stdlib.( lor )".
(* stdlib/stdlib.mli  val lsl : int -> int -> int *)
Parameter lsl : int -> int -> M int.
Extract Inlined Constant lsl => "Stdlib.( lsl )".
(* stdlib/stdlib.mli  val lsr : int -> int -> int *)
Parameter lsr : int -> int -> M int.
Extract Inlined Constant lsr => "Stdlib.( lsr )".
(* NOT DECLARED: ( ^ ): an operator of Stdlib: the kit and Rocq have their own. *)
(* ignore: in the kit (Port_monad.v). *)
(* stdlib/stdlib.mli  val string_of_int : int -> string *)
Parameter string_of_int : int -> M string.
Extract Inlined Constant string_of_int => "Stdlib.string_of_int".
(* stdlib/stdlib.mli  val fst : 'a * 'b -> 'a *)
Parameter fst : forall {A B : Type}, (A * B) -> M A.
Extract Inlined Constant fst => "Stdlib.fst".
(* stdlib/stdlib.mli  val snd : 'a * 'b -> 'b *)
Parameter snd : forall {A B : Type}, (A * B) -> M B.
Extract Inlined Constant snd => "Stdlib.snd".
(* NOT DECLARED: ( @ ): an operator of Stdlib: the kit and Rocq have their own. *)
(* stdlib/stdlib.mli  type out_channel *)
Parameter out_channel : Type.
Extract Inlined Constant out_channel => "Stdlib.out_channel".
(* stdlib/stdlib.mli  val open_out : string -> out_channel *)
Parameter open_out : string -> M out_channel.
Extract Inlined Constant open_out => "Stdlib.open_out".
(* stdlib/stdlib.mli  val close_out : out_channel -> unit *)
Parameter close_out : out_channel -> M unit.
Extract Inlined Constant close_out => "Stdlib.close_out".
(* ref: in the kit (Port_monad.v). *)
(* NOT DECLARED: ( ! ): an operator of Stdlib: the kit and Rocq have their own. *)
(* NOT DECLARED: ( := ): an operator of Stdlib: the kit and Rocq have their own. *)
(* stdlib/stdlib.mli  val incr : int ref -> unit *)
Parameter incr : ref int -> M unit.
Extract Inlined Constant incr => "Stdlib.incr".
(* stdlib/stdlib.mli  val at_exit : (unit -> unit) -> unit *)
Parameter at_exit : (unit -> M unit) -> M unit.
Extract Inlined Constant at_exit => "Stdlib.at_exit".

(* Not in the interface: an empty module with the name of this file. With
   it Rocq's extraction does not open this file's module in the files that
   use it, and prints each of its names in full. So what the real module
   has, and these declarations do not have, hides no other name there. *)
Module Stdlib_. End Stdlib_.
