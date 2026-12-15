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

(** Marks of the runtime's mutable objects.

    Lean marks an object as shared between threads in its header. There is no
    such header here, so every mutable object of the runtime (an array, a
    reference, a thunk, a task) has a mark as its first field, which says what
    the object is and whether it may be reached from several domains.
    [Lean_share] finds these objects, among everything else that Lean code
    builds, by comparing the first field of a block with the marks, which
    nothing else holds. *)

type kind =
  | Array
  | Byte_array
  | Float_array
  | Ref
  | Thunk
  | Task
  | Nothing

type t =
  { kind : kind;
    shared : bool
  }

let array_local = { kind = Array; shared = false }

let array_shared = { kind = Array; shared = true }

let byte_array_local = { kind = Byte_array; shared = false }

let byte_array_shared = { kind = Byte_array; shared = true }

let float_array_local = { kind = Float_array; shared = false }

let float_array_shared = { kind = Float_array; shared = true }

let ref_local = { kind = Ref; shared = false }

let ref_shared = { kind = Ref; shared = true }

let thunk_local = { kind = Thunk; shared = false }

let thunk_shared = { kind = Thunk; shared = true }

let task_local = { kind = Task; shared = false }

let task_shared = { kind = Task; shared = true }

(** What [find] gives for anything that is not a mark. *)
let nothing = { kind = Nothing; shared = false }

let marks =
  [ array_local;
    array_shared;
    byte_array_local;
    byte_array_shared;
    float_array_local;
    float_array_shared;
    ref_local;
    ref_shared;
    thunk_local;
    thunk_shared;
    task_local;
    task_shared ]

(** The mark that [x] is, if it is one. *)
let find (x : Obj.t) =
  let rec go = function
    | [] -> nothing
    | mark :: marks -> if x == Obj.repr mark then mark else go marks
  in
  go marks

let shared t =
  match t.kind with
  | Array -> array_shared
  | Byte_array -> byte_array_shared
  | Float_array -> float_array_shared
  | Ref -> ref_shared
  | Thunk -> thunk_shared
  | Task -> task_shared
  | Nothing -> nothing
