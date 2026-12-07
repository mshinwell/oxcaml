(**************************************************************************)
(*                                                                        *)
(*                                 OCaml                                  *)
(*                                                                        *)
(*                       Pierre Chambart, OCamlPro                        *)
(*           Mark Shinwell and Leo White, Jane Street Europe              *)
(*                                                                        *)
(*   Copyright 2013--2020 OCamlPro SAS                                    *)
(*   Copyright 2014--2020 Jane Street Group LLC                           *)
(*                                                                        *)
(*   All rights reserved.  This file is distributed under the terms of    *)
(*   the GNU Lesser General Public License version 2.1, with the          *)
(*   special exception on linking described in the file LICENSE.          *)
(*                                                                        *)
(**************************************************************************)

module Int = Numbers.Int

module Id = struct
  include Int

  let flags_size_in_bits = 3

  let flags_shift = Sys.int_size - flags_size_in_bits

  let mask_selecting_bottom_bits = -1 lsr flags_size_in_bits

  let create t flags =
    if flags < 0 || flags >= 1 lsl (flags_size_in_bits + 1)
    then Misc.fatal_errorf "Flags value 0x%x out of range" flags;
    t land mask_selecting_bottom_bits lor (flags lsl flags_shift)

  let flags t = t lsr flags_shift
end

module Make (E : sig
  type t

  val flags : int

  val print : Format.formatter -> t -> unit

  val hash : t -> int

  val equal : t -> t -> bool
end) =
struct
  (* As of writing, every [E.hash] reaching these tables is already well
     distributed in the low bits and the identity function would do; we mix
     defensively against future ones that aren't. The mixer is a bijection, so
     it never merges distinct ids. Multiplier from xxHash. *)
  let mix t =
    let mixed = t lxor (t lsr 31) in
    let h = mixed * 0x27d4eb2f in
    h lxor (h lsr 29)

  module HT = Hashtbl.Make (struct
    type t = int

    let hash (t : t) = mix t

    let equal t1 t2 = t1 == t2
  end)

  module Ids = Hashtbl.Make (struct
    type t = E.t

    let hash t = mix (E.hash t)

    let equal = E.equal
  end)

  let () = assert (E.flags lsr Id.flags_size_in_bits = 0)

  (* [ids] is the inverse of [elts]. *)
  type t =
    { elts : E.t HT.t;
      ids : Id.t Ids.t
    }

  let create () = { elts = HT.create 20_000; ids = Ids.create 20_000 }

  (* The ids are given out in the order in which the elements are first added,
     so they do not depend on [E.hash]. There is one counter for all the tables
     of this module: an id of one table never stands for an element of
     another. *)
  let next_id = ref 0

  (* Never inlined: its callers keep the size they had when [add] was too large
     to be inlined into them. *)
  let[@inline never] add t elt =
    match Ids.find t.ids elt with
    | id -> id
    | exception Not_found ->
      if !next_id > Id.mask_selecting_bottom_bits
      then Misc.fatal_errorf "No ids left for@ %a" E.print elt;
      let id = Id.create !next_id E.flags in
      incr next_id;
      HT.add t.elts id elt;
      Ids.add t.ids elt id;
      id

  let add_with_id t elt id =
    assert (Id.flags id = E.flags);
    if
      id land Id.mask_selecting_bottom_bits >= !next_id
      || HT.mem t.elts id || Ids.mem t.ids elt
    then Misc.fatal_errorf "Cannot give the id %d to@ %a" id E.print elt;
    HT.add t.elts id elt;
    Ids.add t.ids elt id

  let find t id =
    assert (Id.flags id = E.flags);
    HT.find t.elts id

  (* We serialize a table using the exact same format we use in memory for
     [elts], except that we only store the data for the exported elements. *)
  type serializable = E.t HT.t

  let export t ~iter =
    let exported = HT.create 0 in
    iter (fun id -> HT.replace exported id (find t id));
    exported

  let import t id =
    assert (Id.flags id = E.flags);
    try HT.find t id
    with Not_found ->
      Misc.fatal_error "Id was not exported from this compilation unit."
end
