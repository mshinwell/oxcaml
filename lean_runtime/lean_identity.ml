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

(** Numbers that identify objects.

    Lean code takes the address of an object and expects it never to change: it
    uses addresses as keys of hash tables, for instance. Here the minor
    collector moves objects. An object that is no longer in the minor heap stays
    where it is (the major heap is only compacted on request), so its address
    identifies it, unless it was asked for its identity while it was still in
    the minor heap: such an object is given a number that is not an address,
    which a table remembers for as long as the object lives. *)

external pointer_as_int : Obj.t -> int = "%identity"

(** A number made from the address of [x]. The result of [pointer_as_int] is
    still the pointer, which is not a valid [int]; setting its lowest bit makes
    it one. *)
let[@inline] address_bits x = Sys.opaque_identity (pointer_as_int x) lor 1

external is_old : Obj.t -> bool = "caml_obj_is_shared" [@@noalloc]

type entry =
  { weak : Obj.t Weak.t;
    id : int
  }

let[@inline] object_of entry = Weak.get entry.weak 0

(* The numbers made from addresses are odd, and these are even. *)
let next_id = Atomic.make 1

let fresh_id () = Atomic.fetch_and_add next_id 1 * 2

(** The numbered objects that have left the minor heap, by address. An entry
    whose object has died may share its address with a later object: entries are
    checked against the object, and replaced. *)
let old : (int, entry) Hashtbl.t = Hashtbl.create 64

let old_lock = Mutex.create ()

let sweep_at = ref 1024

let sweep () =
  if Hashtbl.length old > !sweep_at
  then (
    Hashtbl.filter_map_inplace
      (fun _ entry -> if Weak.check entry.weak 0 then Some entry else None)
      old;
    sweep_at := (2 * Hashtbl.length old) + 1024)

let old_id x =
  let address = address_bits x in
  Mutex.protect old_lock (fun () ->
      match Hashtbl.find_opt old address with
      | None -> address
      | Some entry -> (
        match object_of entry with
        | Some found when found == x -> entry.id
        | Some _ | None -> address))

(** The numbered objects of this domain's minor heap, by address: their
    addresses are good until the next minor collection, which [canary] reveals
    by leaving the minor heap itself. *)
type young =
  { mutable canary : Obj.t;
    table : (int, entry) Hashtbl.t
  }

let fresh_canary () = Obj.repr (Sys.opaque_identity (ref 0))

(* The checked interface to domain-local state only hands out values that any
   domain may hold. This state is never passed on: only the domain that it
   belongs to uses it. *)
let young =
  (Domain.DLS.new_key [@alert "-unsafe_multidomain"]) (fun () ->
      { canary = fresh_canary (); table = Hashtbl.create 64 })

let[@inline] young_of_domain () =
  (Domain.DLS.get [@alert "-unsafe_multidomain"]) young

let[@inline] collected young = is_old young.canary

(** After a minor collection: the objects in [young.table] that are alive are in
    the major heap now. *)
let migrate young =
  Mutex.protect old_lock (fun () ->
      Hashtbl.iter
        (fun _ entry ->
          match object_of entry with
          | Some x -> Hashtbl.replace old (address_bits x) entry
          | None -> ())
        young.table;
      sweep ());
  Hashtbl.reset young.table;
  young.canary <- fresh_canary ()

(** The number of [x], which is in the minor heap, or [None] if a minor
    collection got in the way. *)
let young_id young x =
  let entry =
    match Hashtbl.find_opt young.table (address_bits x) with
    | Some entry -> entry
    | None ->
      let weak = Weak.create 1 in
      Weak.set weak 0 (Some x);
      let entry = { weak; id = fresh_id () } in
      (* [x] is only entered under an address read with no collection since the
         lookup above. *)
      let address = address_bits x in
      if not (collected young) then Hashtbl.add young.table address entry;
      entry
  in
  if collected young then None else Some entry.id

(** A number that identifies the block [x] for as long as it lives. *)
let rec id (x : Obj.t) : int =
  let young = young_of_domain () in
  if collected young then migrate young;
  if is_old x
  then
    let id = old_id x in
    if collected young then id_after_collection x else id
  else match young_id young x with Some id -> id | None -> id x

(* A collection since [migrate] may have moved an object of [young.table],
   perhaps [x] itself. *)
and id_after_collection x = id x
