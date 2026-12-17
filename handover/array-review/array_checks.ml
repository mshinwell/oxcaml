(* Scratch version of the checks to be merged into runtime_checks.ml. *)

module R = Lean_runtime

let fail fmt =
  Printf.ksprintf
    (fun message ->
      prerr_endline ("runtime_checks: " ^ message);
      exit 1)
    fmt

let check condition fmt =
  Printf.ksprintf (fun message -> if not condition then fail "%s" message) fmt

let nat = R.nat_of_int

let to_bool b = R.tag b <> 0

(* BEGIN *)

(* Arrays against a model. Each version of an array is kept with the elements
   that it must hold, and after every step every version is read in full and
   its representation is checked against what [lean_array.ml] says of it. The
   collector runs with a small minor heap, with collections of every kind in
   between. *)

let usize i = R.unbox_nativeint (Nativeint.of_int i)

let field_int block i : int = Obj.obj (Obj.field block i)

let scanned block = Obj.size block = 0 || Obj.tag block = 0

let unscanned block = Obj.size block = 0 || Obj.tag block = Obj.abstract_tag

let is_marked_shared handle =
  Lean_mark.is_shared (Lean_mark.find (Obj.field handle 0))

(* What must hold of an array and of its log at any time. *)
let array_invariants what ~seed (a : Lean_array.t) =
  let check condition law =
    check condition "%s: %s (seed %d)" what law seed
  in
  let handle = Obj.repr a in
  let log = Obj.field handle 1 in
  let position = field_int handle 2 and size = field_int handle 3 in
  let buffer = Obj.field log 0 and entries = Obj.field log 4 in
  let log_size = field_int log 1 and length = field_int log 2 in
  let capacity = field_int log 3 in
  let scalars : bool = Obj.obj (Obj.field log 5) in
  let room = Obj.size buffer in
  check (size = Lean_array.size a) "the size is not where it is expected";
  check (0 <= position && position <= length) "a position beyond the log";
  check (0 <= size && size <= room) "an array longer than its buffer";
  check (-1 <= log_size && log_size <= room) "a log longer than its buffer";
  check
    (length <= capacity && 2 * capacity <= Obj.size entries)
    "a log with more entries than it has room for";
  check
    (log_size < 0 || capacity <= log_size + 16)
    "a log may keep more elements than documented";
  if scalars
  then (
    check
      (unscanned entries && (scanned buffer || unscanned buffer))
      "scalars are logged in a block that the collector looks into";
    for i = 0 to Int.max size log_size - 1 do
      check (Obj.is_int (Obj.field buffer i)) "a block among scalars"
    done)
  else
    check
      (scanned buffer && scanned entries)
      "values in a block that the collector does not look into";
  for n = 0 to length - 1 do
    let index = Obj.field entries (2 * n) in
    check
      (Obj.is_int index && 0 <= Obj.obj index && Obj.obj index < room)
      "an entry for an index outside the buffer";
    if scalars
    then
      check
        (Obj.is_int (Obj.field entries ((2 * n) + 1)))
        "a block logged among scalars"
  done;
  if Obj.size entries > 0 && Obj.tag entries = 0
  then
    for i = 2 * length to Obj.size entries - 1 do
      check
        (Obj.field entries i == Obj.repr 0)
        "a field of the log that was written before its entry was recorded"
    done;
  if room > 0 && Obj.tag buffer = 0 && log_size >= 0
  then
    for i = log_size to room - 1 do
      check
        (Obj.is_int (Obj.field buffer i))
        "a block in the buffer beyond the elements"
    done;
  if is_marked_shared handle
  then
    check
      (log_size = -1 && position = length && Obj.size entries = 0)
      "a shared array that could be updated, or that keeps a log"

(* The same for byte arrays and float arrays, given the length of a buffer. *)
let scalar_array_invariants what ~seed ~room ~limit (a : (_, _) Lean_sarray.t) =
  let check condition law =
    check condition "%s: %s (seed %d)" what law seed
  in
  let handle = Obj.repr a in
  let log = Obj.field handle 1 in
  let position = field_int handle 2 and size = field_int handle 3 in
  let buffer = Obj.field log 0 and indices = Obj.field log 4 in
  let saved = Obj.field log 5 in
  let log_size = field_int log 1 and length = field_int log 2 in
  let capacity = field_int log 3 in
  let buffer_room = room buffer in
  check (size = Lean_sarray.size a) "the size is not where it is expected";
  check (0 <= position && position <= length) "a position beyond the log";
  check (0 <= size && size <= buffer_room) "an array longer than its buffer";
  check
    (-1 <= log_size && log_size <= buffer_room)
    "a log longer than its buffer";
  check (unscanned indices) "indices in a block that the collector looks into";
  check
    (length <= capacity
    && capacity <= Obj.size indices
    && Obj.size indices = room saved)
    "a log with more entries than it has room for";
  check
    (log_size < 0 || capacity <= limit log_size)
    "a log may keep more elements than documented";
  for n = 0 to length - 1 do
    let index = Obj.field indices n in
    check
      (Obj.is_int index && 0 <= Obj.obj index && Obj.obj index < buffer_room)
      "an entry for an index outside the buffer"
  done;
  if is_marked_shared handle
  then
    check
      (log_size = -1 && position = length && Obj.size indices = 0)
      "a shared array that could be updated, or that keeps a log"

(* Collections of every kind, often. *)
let pressure state =
  match Random.State.int state 2048 with
  | 0 -> Gc.compact ()
  | n when n < 6 -> Gc.full_major ()
  | n when n < 48 -> ignore (Gc.major_slice 0 : int)
  | n when n < 400 -> Gc.minor ()
  | _ -> ()

(* Elements of every kind. *)
type kind =
  | Scalars  (** Small numbers only. *)
  | Blocks  (** Blocks from the start. *)
  | Late  (** Small numbers, and a block now and then. *)
  | Floats  (** Boxed floats only. *)
  | Mixed  (** Anything, arrays included. *)

let kind_name = function
  | Scalars -> "scalars"
  | Blocks -> "blocks"
  | Late -> "scalars then blocks"
  | Floats -> "floats"
  | Mixed -> "anything"

let long_lived = Array.init 64 (fun i -> Obj.repr (ref i))

(* An element that a version must hold. It is in a record so that no array of
   the model is ever an array of unboxed floats. *)
type cell = { it : Obj.t }

type version =
  { array : Lean_array.t;
    expected : cell array
  }

let block state n =
  match Random.State.int state 4 with
  | 0 -> Obj.repr (Some n)
  | 1 -> Obj.repr (float_of_int n)
  | 2 -> long_lived.(n land 63)
  | _ -> Obj.repr (string_of_int n)

let new_element kind state (versions : version array) =
  let n = Random.State.int state 1000 in
  match kind with
  | Scalars -> Obj.repr n
  | Blocks -> block state n
  | Late -> if Random.State.int state 120 = 0 then block state n else Obj.repr n
  | Floats -> Obj.repr (float_of_int n)
  | Mixed -> (
    match Random.State.int state 12 with
    | 0 ->
      (* A version of the array itself, which may be an earlier one. *)
      Obj.repr versions.(Random.State.int state (Array.length versions)).array
    | n' when n' < 5 -> Obj.repr n
    | _ -> block state n)

let verify what ~seed (v : version) =
  let size = Array.length v.expected in
  check
    (Lean_array.size v.array = size)
    "%s: the size of a version is %d, not %d (seed %d)" what
    (Lean_array.size v.array) size seed;
  for i = 0 to size - 1 do
    check
      (Lean_array.get v.array i == v.expected.(i).it)
      "%s: element %d of a version of size %d (seed %d)" what i size seed
  done;
  array_invariants what ~seed v.array

(* The operations, through the functions that Lean code calls. *)

let lean (a : Lean_array.t) : Obj.t R.lean_array = Obj.magic a

let plain (a : Obj.t R.lean_array) : Lean_array.t = Obj.magic a

let with_element expected i x =
  let expected = Array.copy expected in
  expected.(i) <- { it = x };
  expected

let values (cells : cell array) = List.map (fun c -> c.it) (Array.to_list cells)

let set kind state versions (v : version) =
  let size = Array.length v.expected in
  if size = 0
  then v
  else
    let i = Random.State.int state size in
    let x = new_element kind state versions in
    let array =
      match Random.State.int state 3 with
      | 0 -> R.lean_array_fset (lean v.array) (nat i) x
      | 1 -> R.lean_array_uset (lean v.array) (usize i) x
      | _ -> R.lean_array_set (lean v.array) (nat i) x
    in
    { array = plain array; expected = with_element v.expected i x }

let push kind state versions (v : version) =
  let x = new_element kind state versions in
  { array = plain (R.lean_array_push (lean v.array) x);
    expected = Array.append v.expected [| { it = x } |]
  }

(* Also of an empty array, which is left as it is. *)
let pop _ _ _ (v : version) =
  let size = Array.length v.expected in
  { array = plain (R.lean_array_pop (lean v.array));
    expected = Array.sub v.expected 0 (Int.max 0 (size - 1))
  }

(* Also of an element with itself, and out of bounds, which changes nothing. *)
let swap _ state _ (v : version) =
  let size = Array.length v.expected in
  let i = Random.State.int state (size + 1) in
  let j = Random.State.int state (size + 1) in
  let array = plain (R.lean_array_swap (lean v.array) (nat i) (nat j)) in
  if i < size && j < size
  then
    let expected = Array.copy v.expected in
    expected.(i) <- v.expected.(j);
    expected.(j) <- v.expected.(i);
    { array; expected }
  else (
    check (array == v.array) "a swap out of bounds made an array";
    v)

(* [Array.modify] as Lean has it: two updates of one element, the first of
   which stores a scalar. *)
let modify kind state versions (v : version) =
  let size = Array.length v.expected in
  if size = 0
  then v
  else
    let i = Random.State.int state size in
    let x = new_element kind state versions in
    let taken = R.lean_array_uset (lean v.array) (usize i) (Obj.repr 0) in
    { array = plain (R.lean_array_uset taken (usize i) x);
      expected = with_element v.expected i x
    }

(* An array that has nothing to do with the one given, made in each of the
   ways there are. *)
let start_again kind state versions (v : version) =
  let size =
    if Random.State.bool state
    then Array.length v.expected
    else Random.State.int state 40
  in
  let elements =
    Array.init size (fun _ -> { it = new_element kind state versions })
  in
  match Random.State.int state 5 with
  | 0 ->
    let x = new_element kind state versions in
    { array = plain (R.lean_mk_array (nat size) x);
      expected = Array.make size { it = x }
    }
  | 1 ->
    { array = Lean_array.init size (fun i -> elements.(i).it);
      expected = elements
    }
  | 2 ->
    { array = plain (R.lean_array_mk (values elements));
      expected = elements
    }
  | 3 ->
    (* With room for some of the elements, all of them, or more. *)
    let capacity = Random.State.int state (2 * (size + 1)) in
    let empty = R.lean_mk_empty_array_with_capacity (nat capacity) in
    { array =
        plain
          (Array.fold_left
             (fun a x -> R.lean_array_push a x.it)
             empty elements);
      expected = elements
    }
  | _ ->
    { array =
        Obj.magic (Lean_types.Array.of_list (values elements))
        (* [Lean_types.Array.t] is [Lean_array.t]. *);
      expected = elements
    }

(* What a value is, for comparing copies: the collector may have moved it, and
   a copy is another object. *)
let rec shape (x : Obj.t) =
  if Obj.is_int x
  then Printf.sprintf "%d" (Obj.obj x : int)
  else if Obj.tag x = Obj.double_tag
  then Printf.sprintf "%h" (Obj.obj x : float)
  else if Obj.tag x = Obj.string_tag
  then Printf.sprintf "%S" (Obj.obj x : string)
  else
    match Lean_mark.kind (Lean_mark.find (Obj.field x 0)) with
    | Array ->
      let a : Lean_array.t = Obj.obj x in
      Printf.sprintf "#%d" (Lean_array.size a)
    | Byte_array | Float_array | Ref | Thunk | Task | Nothing ->
      Printf.sprintf "(%s)" (shape (Obj.field x 0))

let shapes (xs : Obj.t list) = String.concat "," (List.map shape xs)

(* Whole arrays, read in the ways there are. *)
let read_whole what ~seed state (v : version) =
  let expected = shapes (values v.expected) in
  let same how actual =
    check
      (String.equal (shapes actual) expected)
      "%s: %s of a version differs (seed %d)" what how seed
  in
  match Random.State.int state 4 with
  | 0 -> same "the list" (R.lean_array_to_list (lean v.array))
  | 1 -> same "the list for OxCaml" (Lean_types.Array.to_list (Obj.magic v.array))
  | 2 -> (
    match R.lean_runtime_deep_copy v.array with
    | Ok copy ->
      check (copy != v.array || Array.length v.expected = 0) "no copy";
      same "the deep copy" (Lean_array.to_list copy);
      array_invariants what ~seed copy
    | Error _ -> fail "%s: an array is not copied (seed %d)" what seed)
  | _ ->
    let common : Lean_array.t = R.lean_sharecommon_quick v.array in
    same "the array with common subterms shared" (Lean_array.to_list common)

(* Another domain reads a version that has been shared with it, and makes
   versions of its own from it, while this one goes on with the others. *)
let in_another_domain kind ~seed (v : version) =
  ignore (Lean_share.share (Obj.repr v.array) : Lean_share.t);
  let what = "arrays, in another domain" in
  (Domain.spawn [@alert "-use_multicore-unsafe_multidomain"]) (fun () ->
      let state = Random.State.make [| seed; 77 |] in
      let mine = ref v in
      for _ = 1 to 200 do
        verify what ~seed v;
        let from = if Random.State.int state 4 = 0 then v else !mine in
        let update =
          match Random.State.int state 4 with
          | 0 -> set
          | 1 -> push
          | 2 -> pop
          | _ -> swap
        in
        mine := update kind state [| v |] from;
        verify what ~seed !mine
      done)

let updates = [| set; set; set; modify; push; push; pop; swap; start_again |]

let check_array_model kind ~seed ~size ~steps =
  let what = "arrays of " ^ kind_name kind in
  let state = Random.State.make [| seed; size; steps |] in
  let count = 24 in
  let first =
    let elements = Array.init size (fun i -> { it = Obj.repr i }) in
    { array = Lean_array.of_list (values elements);
      expected = elements
    }
  in
  let versions = Array.make count first in
  let newest = ref 0 in
  let domains = ref [] in
  let step update =
    (* Usually the version made last, which is updated in place. *)
    let from =
      if Random.State.int state 6 = 0
      then Random.State.int state count
      else !newest
    in
    let next = update kind state versions versions.(from) in
    let into = Random.State.int state count in
    versions.(into) <- next;
    newest := into;
    pressure state;
    Array.iter (verify what ~seed) versions
  in
  for _ = 1 to steps do
    (match Random.State.int state 40 with
    | 0 ->
      (* As many updates of one version as its log may have, or one fewer,
         or a few more. *)
      let limit = Array.length versions.(!newest).expected + 16 in
      let update = [| set; swap; modify; pop |].(Random.State.int state 4) in
      for _ = 1 to limit - 2 + Random.State.int state 5 do
        let next = update kind state versions versions.(!newest) in
        versions.(!newest) <- next
      done;
      step update
    | 1 ->
      ignore
        (Lean_share.share
           (Obj.repr versions.(Random.State.int state count).array)
          : Lean_share.t)
    | 2 -> read_whole what ~seed state versions.(Random.State.int state count)
    | 3 when List.length !domains < 2 && Random.State.int state 8 = 0 ->
      let v = versions.(Random.State.int state count) in
      domains := in_another_domain kind ~seed v :: !domains
    | _ -> ());
    step updates.(Random.State.int state (Array.length updates))
  done;
  List.iter Domain.join !domains;
  Array.iter (verify what ~seed) versions

(* The same for byte arrays, against [bytes]. *)

type byte_version =
  { bytes : R.byte_array;
    contents : bytes
  }

let byte_limit size = (size / 8) + 16

let verify_bytes ~seed (v : byte_version) =
  let what = "byte arrays" in
  let size = Bytes.length v.contents in
  check
    (Lean_sarray.size v.bytes = size)
    "%s: the size of a version is %d, not %d (seed %d)" what
    (Lean_sarray.size v.bytes) size seed;
  for i = 0 to size - 1 do
    check
      (R.tag (R.lean_byte_array_uget v.bytes (usize i))
      = Char.code (Bytes.get v.contents i))
      "%s: element %d of a version of size %d (seed %d)" what i size seed
  done;
  scalar_array_invariants what ~seed
    ~room:(fun buffer -> Bytes.length (Obj.obj buffer))
    ~limit:byte_limit v.bytes

(* What [ByteArray.copySlice] gives. *)
let copy_slice_model src src_off dest dest_off len =
  let ssz = Bytes.length src and dsz = Bytes.length dest in
  if src_off > ssz
  then dest
  else
    let len = Int.min len (ssz - src_off) in
    let pos = Int.min dest_off dsz in
    let result = Bytes.extend dest 0 (Int.max dsz (pos + len) - dsz) in
    Bytes.blit src src_off result pos len;
    result

let byte_update ~seed state (versions : byte_version array) (v : byte_version)
    =
  let size = Bytes.length v.contents in
  let byte = Random.State.int state 256 in
  let index = if size = 0 then 0 else Random.State.int state size in
  let with_bytes pos set =
    let contents = Bytes.copy v.contents in
    set contents pos;
    contents
  in
  match Random.State.int state 14 with
  | (0 | 1 | 2) when size > 0 ->
    let bytes =
      match Random.State.int state 3 with
      | 0 -> R.lean_byte_array_uset v.bytes (usize index) (R.untag byte)
      | 1 -> R.lean_byte_array_fset v.bytes (nat index) (R.untag byte)
      | _ -> R.lean_byte_array_set v.bytes (nat index) (R.untag byte)
    in
    { bytes;
      contents = with_bytes index (fun b i -> Bytes.set_uint8 b i byte)
    }
  | 3 when size >= 2 ->
    let pos = Random.State.int state (size - 1) in
    let x = Random.State.int state 0x10000 in
    { bytes = R.lean_byte_array_uset_uint16_le v.bytes (usize pos) (R.untag x);
      contents = with_bytes pos (fun b i -> Bytes.set_uint16_le b i x)
    }
  | 4 when size >= 4 ->
    let pos = Random.State.int state (size - 3) in
    let x = Random.State.bits state lor (Random.State.bits state lsl 30) in
    let x = x land 0xffff_ffff in
    { bytes = R.lean_byte_array_uset_uint32_le v.bytes (usize pos) (R.untag x);
      contents =
        with_bytes pos (fun b i -> Bytes.set_int32_le b i (Int32.of_int x))
    }
  | 5 when size >= 8 ->
    let pos = Random.State.int state (size - 7) in
    let x = Random.State.int64 state Int64.max_int in
    let x = if Random.State.bool state then Int64.neg x else x in
    { bytes =
        R.lean_byte_array_uset_uint64_le v.bytes (usize pos) (R.unbox_int64 x);
      contents = with_bytes pos (fun b i -> Bytes.set_int64_le b i x)
    }
  | 6 | 7 ->
    (* From any version, this one included, to any place, the end included
       and beyond, of any length. *)
    let src = versions.(Random.State.int state (Array.length versions)) in
    let src = if Random.State.int state 3 = 0 then v else src in
    let src_off = Random.State.int state (Bytes.length src.contents + 2) in
    let dest_off = Random.State.int state (size + 3) in
    let len =
      if Random.State.int state 4 = 0
      then Random.State.int state 400
      else Random.State.int state 12
    in
    { bytes =
        R.lean_byte_array_copy_slice src.bytes (nat src_off) v.bytes
          (nat dest_off) (nat len) (R.untag 1);
      contents = copy_slice_model src.contents src_off v.contents dest_off len
    }
  | 8 ->
    (* Mostly by a little, which happens in place; to more than there is
       now and then, which changes nothing. *)
    let n =
      if Random.State.int state 4 = 0
      then Random.State.int state (size + 3)
      else Int.max 0 (size - Random.State.int state 4)
    in
    let bytes = R.lean_byte_array_shrink v.bytes (nat n) in
    if n >= size
    then (
      check (bytes == v.bytes) "shrinking to a larger size made an array";
      v)
    else { bytes; contents = Bytes.sub v.contents 0 n }
  | 9 when Random.State.int state 6 = 0 -> (
    (* An array that has nothing to do with the one given. *)
    let size = Random.State.int state 40 in
    let contents =
      Bytes.init size (fun _ -> Char.chr (Random.State.int state 256))
    in
    match Random.State.int state 5 with
    | 0 ->
      { bytes = R.lean_byte_array_replicate (nat size) (R.untag byte);
        contents = Bytes.make size (Char.chr byte)
      }
    | 1 ->
      { bytes = R.lean_string_to_utf8 (Bytes.to_string contents); contents }
    | 2 ->
      let data =
        Lean_array.init size (fun i ->
            Obj.repr (Char.code (Bytes.get contents i)))
      in
      { bytes = R.lean_byte_array_mk data; contents }
    | 3 ->
      let capacity = Random.State.int state (2 * (size + 1)) in
      let empty = R.lean_mk_empty_byte_array (nat capacity) in
      { bytes =
          Bytes.fold_left
            (fun a c -> R.lean_byte_array_push a (R.untag (Char.code c)))
            empty contents;
        contents
      }
    | _ ->
      { bytes = Obj.magic (Lean_types.Byte_array.of_bytes contents);
        contents = Bytes.copy contents
      })
  | _ ->
    ignore (seed : int);
    { bytes = R.lean_byte_array_push v.bytes (R.untag byte);
      contents = Bytes.cat v.contents (Bytes.make 1 (Char.chr byte))
    }

(* Whole byte arrays, read in the ways there are. *)
let read_bytes ~seed state (versions : byte_version array) (v : byte_version) =
  let size = Bytes.length v.contents in
  let text = Bytes.to_string v.contents in
  let law condition what =
    check condition "byte arrays: %s (seed %d)" what seed
  in
  let other = versions.(Random.State.int state (Array.length versions)) in
  match Random.State.int state 8 with
  | 0 ->
    law
      (String.equal (R.lean_string_from_utf8_unchecked v.bytes) text)
      "the string of a version"
  | 1 ->
    law
      (to_bool (R.lean_string_validate_utf8 v.bytes)
      = String.is_valid_utf_8 text)
      "whether a version is UTF-8"
  | 2 ->
    let data = R.lean_byte_array_data v.bytes in
    law
      (List.map Obj.obj (Lean_array.to_list data)
      = List.init size (fun i -> Char.code text.[i]))
      "the elements of a version as an array"
  | 3 ->
    law
      (Bytes.equal
         (Lean_types.Byte_array.to_bytes (Obj.magic v.bytes))
         v.contents)
      "the bytes for OxCaml"
  | 4 ->
    law
      (to_bool (R.lean_byte_array_dec_lt v.bytes other.bytes)
      = (Bytes.compare v.contents other.contents < 0))
      "the order of versions"
  | 5 ->
    let equal = Bytes.equal v.contents other.contents in
    law
      (to_bool (R.lean_sarray_dec_eq v.bytes other.bytes) = equal)
      "equality of versions";
    if equal
    then
      law
        (Int64.equal
           (R.box_int64 (R.lean_byte_array_hash v.bytes))
           (R.box_int64 (R.lean_byte_array_hash other.bytes)))
        "the hashes of equal versions"
  | 6 when size >= 8 ->
    let pos = Random.State.int state (size - 7) in
    law
      (R.tag (R.lean_byte_array_uget_uint16_le v.bytes (usize pos))
       = Bytes.get_uint16_le v.contents pos
      && R.tag (R.lean_byte_array_uget_uint32_le v.bytes (usize pos))
         = Int32.to_int (Bytes.get_int32_le v.contents pos) land 0xffff_ffff
      && Int64.equal
           (R.box_int64 (R.lean_byte_array_uget_uint64_le v.bytes (usize pos)))
           (Bytes.get_int64_le v.contents pos))
      "numbers of several bytes"
  | _ -> (
    match R.lean_runtime_deep_copy v.bytes with
    | Ok copy ->
      law
        (to_bool (R.lean_sarray_dec_eq copy v.bytes) && copy != v.bytes)
        "the deep copy of a version"
    | Error _ -> law false "a byte array is not copied")

let bytes_in_another_domain ~seed (v : byte_version) =
  ignore (Lean_share.share (Obj.repr v.bytes) : Lean_share.t);
  (Domain.spawn [@alert "-use_multicore-unsafe_multidomain"]) (fun () ->
      let state = Random.State.make [| seed; 78 |] in
      let mine = ref v in
      for _ = 1 to 200 do
        verify_bytes ~seed v;
        let from = if Random.State.int state 4 = 0 then v else !mine in
        mine := byte_update ~seed state [| v; !mine |] from;
        verify_bytes ~seed !mine
      done)

let check_byte_array_model ~seed ~size ~steps =
  let state = Random.State.make [| seed; size; steps; 1 |] in
  let count = 24 in
  let first =
    let contents = Bytes.init size (fun i -> Char.chr (i land 255)) in
    { bytes = R.lean_string_to_utf8 (Bytes.to_string contents); contents }
  in
  let versions = Array.make count first in
  let newest = ref 0 in
  let domains = ref [] in
  let step () =
    let from =
      if Random.State.int state 6 = 0
      then Random.State.int state count
      else !newest
    in
    let next = byte_update ~seed state versions versions.(from) in
    let into = Random.State.int state count in
    versions.(into) <- next;
    newest := into;
    pressure state;
    Array.iter (verify_bytes ~seed) versions
  in
  for _ = 1 to steps do
    (match Random.State.int state 40 with
    | 0 ->
      (* As many updates of one version as its log may have, or about. *)
      let v = versions.(!newest) in
      let size = Bytes.length v.contents in
      if size > 0
      then
        for i = 1 to byte_limit size - 2 + Random.State.int state 5 do
          let v = versions.(!newest) in
          let index = (7 * i) mod size in
          let contents = Bytes.copy v.contents in
          Bytes.set_uint8 contents index (i land 255);
          versions.(!newest)
            <- { bytes =
                   R.lean_byte_array_uset v.bytes (usize index)
                     (R.untag (i land 255));
                 contents
               }
        done
    | 1 ->
      ignore
        (Lean_share.share
           (Obj.repr versions.(Random.State.int state count).bytes)
          : Lean_share.t)
    | 2 | 3 ->
      read_bytes ~seed state versions versions.(Random.State.int state count)
    | 4 when List.length !domains < 2 && Random.State.int state 8 = 0 ->
      let v = versions.(Random.State.int state count) in
      domains := bytes_in_another_domain ~seed v :: !domains
    | _ -> ());
    step ()
  done;
  List.iter Domain.join !domains;
  Array.iter (verify_bytes ~seed) versions

(* And for float arrays, whose elements are compared bit by bit. *)

type float_version =
  { floats : R.float_array;
    numbers : float array
  }

let float_of_bits state =
  match Random.State.int state 8 with
  | 0 -> Float.nan
  | 1 -> -0.
  | 2 -> Int64.float_of_bits (Random.State.int64 state Int64.max_int)
  | _ -> float_of_int (Random.State.int state 1000)

let same_bits a b = Int64.equal (Int64.bits_of_float a) (Int64.bits_of_float b)

let verify_floats ~seed (v : float_version) =
  let what = "float arrays" in
  let size = Array.length v.numbers in
  check
    (Lean_sarray.size v.floats = size)
    "%s: the size of a version is %d, not %d (seed %d)" what
    (Lean_sarray.size v.floats) size seed;
  for i = 0 to size - 1 do
    check
      (same_bits
         (R.box_float (R.lean_float_array_uget v.floats (usize i)))
         v.numbers.(i))
      "%s: element %d of a version of size %d (seed %d)" what i size seed
  done;
  scalar_array_invariants what ~seed
    ~room:(fun buffer -> Float.Array.length (Obj.obj buffer))
    ~limit:(fun size -> size + 16)
    v.floats

let boxed_floats numbers =
  Lean_array.init (Array.length numbers) (fun i -> Obj.repr numbers.(i))

let float_update state (v : float_version) =
  let size = Array.length v.numbers in
  let x = float_of_bits state in
  match Random.State.int state 10 with
  | (0 | 1 | 2 | 3) when size > 0 ->
    let i = Random.State.int state size in
    let numbers = Array.copy v.numbers in
    numbers.(i) <- x;
    let x = R.unbox_float x in
    { floats =
        (match Random.State.int state 3 with
        | 0 -> R.lean_float_array_uset v.floats (usize i) x
        | 1 -> R.lean_float_array_fset v.floats (nat i) x
        | _ -> R.lean_float_array_set v.floats (nat i) x);
      numbers
    }
  | 4 when Random.State.int state 8 = 0 -> (
    let size = Random.State.int state 40 in
    let numbers = Array.init size (fun _ -> float_of_bits state) in
    match Random.State.int state 3 with
    | 0 -> { floats = R.lean_float_array_mk (boxed_floats numbers); numbers }
    | 1 ->
      let capacity = Random.State.int state (2 * (size + 1)) in
      let empty = R.lean_mk_empty_float_array (nat capacity) in
      { floats =
          Array.fold_left
            (fun a x -> R.lean_float_array_push a (R.unbox_float x))
            empty numbers;
        numbers
      }
    | _ ->
      { floats =
          Obj.magic
            (Lean_types.Float_array.of_floatarray
               (Float.Array.init size (fun i -> numbers.(i))));
        numbers
      })
  | _ ->
    { floats = R.lean_float_array_push v.floats (R.unbox_float x);
      numbers = Array.append v.numbers [| x |]
    }

let read_floats ~seed state (v : float_version) =
  let law condition what =
    check condition "float arrays: %s (seed %d)" what seed
  in
  let same (actual : float list) =
    List.length actual = Array.length v.numbers
    && List.for_all2 same_bits actual (Array.to_list v.numbers)
  in
  match Random.State.int state 3 with
  | 0 ->
    law
      (same
         (List.map Obj.obj (Lean_array.to_list (R.lean_float_array_data v.floats))))
      "the elements of a version as an array"
  | 1 ->
    law
      (same
         (Float.Array.to_list
            (Lean_types.Float_array.to_floatarray (Obj.magic v.floats))))
      "the floats for OxCaml"
  | _ -> (
    match R.lean_runtime_deep_copy v.floats with
    | Ok copy ->
      law
        (copy != v.floats
        && same
             (List.map Obj.obj
                (Lean_array.to_list (R.lean_float_array_data copy))))
        "the deep copy of a version"
    | Error _ -> law false "a float array is not copied")

let check_float_array_model ~seed ~size ~steps =
  let state = Random.State.make [| seed; size; steps; 2 |] in
  let count = 24 in
  let first =
    let numbers = Array.init size float_of_int in
    { floats = R.lean_float_array_mk (boxed_floats numbers); numbers }
  in
  let versions = Array.make count first in
  let newest = ref 0 in
  for _ = 1 to steps do
    (match Random.State.int state 40 with
    | 0 ->
      let size = Array.length versions.(!newest).numbers in
      for _ = 1 to size + 14 + Random.State.int state 5 do
        versions.(!newest) <- float_update state versions.(!newest)
      done
    | 1 ->
      ignore
        (Lean_share.share
           (Obj.repr versions.(Random.State.int state count).floats)
          : Lean_share.t)
    | 2 | 3 -> read_floats ~seed state versions.(Random.State.int state count)
    | _ -> ());
    let from =
      if Random.State.int state 6 = 0
      then Random.State.int state count
      else !newest
    in
    let next = float_update state versions.(from) in
    let into = Random.State.int state count in
    versions.(into) <- next;
    newest := into;
    pressure state;
    Array.iter (verify_floats ~seed) versions
  done

(* Where a log is given up: an array of [size] elements records [size + 16]
   updates in the log that it has, and the next one starts another. Every
   version made on the way keeps its elements. *)

let log_of (a : Lean_array.t) = Obj.field (Obj.repr a) 1

let log_length (a : Lean_array.t) = field_int (log_of a) 2

let check_rollover ~size ~(element : int -> Obj.t) =
  let what = Printf.sprintf "an array of %d elements" size in
  let first =
    let elements = Array.init size (fun i -> { it = element i }) in
    { array = Lean_array.init size (fun i -> elements.(i).it);
      expected = elements
    }
  in
  let limit = size + 16 in
  (* By updates of one element, by exchanges, and by taking elements off. *)
  let by_set (v : version) n =
    let i = n mod size in
    let x = element (1000 + n) in
    { array = Lean_array.set v.array i x;
      expected = with_element v.expected i x
    }
  in
  let by_pop (v : version) _ =
    { array = Lean_array.pop v.array;
      expected = Array.sub v.expected 0 (Array.length v.expected - 1)
    }
  in
  let run name update ~count ~recorded =
    let all = Array.make (count + 1) first in
    for n = 1 to count do
      all.(n) <- update all.(n - 1) n;
      check
        (log_length all.(n).array = recorded n)
        "%s: %d entries after %d %s, not %d" what
        (log_length all.(n).array)
        n name (recorded n);
      (* Earlier versions, read while the later ones are being made. *)
      if n land 3 = 0 then verify what ~seed:0 all.(n / 2)
    done;
    Array.iter (verify what ~seed:0) all;
    Array.iter (verify what ~seed:0) (Array.of_list (List.rev (Array.to_list all)))
  in
  if size > 0
  then
    run "updates" by_set ~count:(limit + 3) ~recorded:(fun n ->
        if n <= limit then n else n - limit - 1);
  (* An element can be taken off in place while the log has fewer entries than
     the array that results may have. *)
  let pops n = if n <= (size + 16) / 2 then n else -1 in
  let count = Int.min size (((size + 16) / 2) + 1) in
  if size > 0
  then
    run "pops" by_pop ~count ~recorded:(fun n ->
        if pops n >= 0 then n else 0)

let check_rollovers () =
  List.iter
    (fun size ->
      check_rollover ~size ~element:(fun i -> Obj.repr i);
      check_rollover ~size ~element:(fun i -> Obj.repr (Some i));
      check_rollover ~size ~element:(fun i ->
          if i mod 5 = 4 then Obj.repr (Some i) else Obj.repr i))
    [1; 2; 7; 15; 16; 17; 255; 256; 257; 300]

(* What an array keeps alive: the elements that its last updates replaced, no
   more of them than it has elements and 16 more; none once it has been shared;
   and nothing once it is not used any more. *)

let[@inline never] replaced_elements ~size ~updates =
  let weak = Weak.create updates in
  let a = ref (Lean_array.make size (Obj.repr 0)) in
  for n = 0 to updates - 1 do
    let x = Obj.repr (ref n) in
    Weak.set weak n (Some x);
    a := Lean_array.set !a (n mod size) x;
    (* It is replaced at once. *)
    a := Lean_array.set !a (n mod size) (Obj.repr n)
  done;
  weak, !a

let alive weak =
  let count = ref 0 in
  for i = 0 to Weak.length weak - 1 do
    if Weak.check weak i then incr count
  done;
  !count

let check_retention () =
  List.iter
    (fun size ->
      let weak, a = replaced_elements ~size ~updates:(10 * (size + 20)) in
      Gc.full_major ();
      check
        (alive weak <= size + 16)
        "an array of %d elements keeps %d that were replaced" size (alive weak);
      ignore (Lean_share.share (Obj.repr a) : Lean_share.t);
      Gc.full_major ();
      check (alive weak = 0)
        "a shared array of %d elements keeps %d that were replaced" size
        (alive weak);
      ignore (Sys.opaque_identity a : Lean_array.t))
    [1; 8; 100; 1000]

(* The cost of an update does not depend on the size of the array, when the
   version that is updated is the one made last: what is allocated for many
   updates is in proportion to their number. *)
let allocated f =
  let words () =
    let s = Gc.quick_stat () in
    s.minor_words +. s.major_words -. s.promoted_words
  in
  let before = words () in
  f ();
  words () -. before

let check_linear_use () =
  let updates = 20_000 in
  List.iter
    (fun size ->
      let a = ref (Lean_array.make size (Obj.repr 0)) in
      let words =
        allocated (fun () ->
            for n = 1 to updates do
              let i = n mod size in
              a := Lean_array.set !a i (Obj.repr n);
              a := Lean_array.swap !a i ((i + 1) mod size);
              a := Lean_array.pop (Lean_array.push !a (Obj.repr n))
            done)
      in
      check
        (words < 64. *. float_of_int updates)
        "updating an array of %d elements in place allocates %.0f words an \
         update"
        size
        (words /. float_of_int updates);
      (* An earlier version is copied when it is first read, and not again. *)
      let old = !a in
      a := Lean_array.set !a 0 (Obj.repr 1);
      let words =
        allocated (fun () ->
            for n = 1 to updates do
              ignore (Sys.opaque_identity (Lean_array.get old (n mod size)))
            done)
      in
      check
        (words < float_of_int (2 * size) +. 64.)
        "reading an earlier version of %d elements allocates %.0f words" size
        words)
    [10; 1000; 100_000]

(* Nor does it depend on the room that the buffer has, when an array has
   become much smaller than it was or was made with room that it does not use:
   a new log does not come with a copy of all of that. *)
let check_spare_room () =
  let updates = 20_000 in
  let within what ~room words =
    check
      (words < 64. *. float_of_int updates)
      "%s, with room for %d, allocates %.0f words an update" what room
      (words /. float_of_int updates)
  in
  List.iter
    (fun (kind, (element : int -> Obj.t)) ->
      List.iter
        (fun room ->
          let a = ref (Lean_array.create ~capacity:0) in
          for n = 1 to room do
            a := Lean_array.push !a (element n)
          done;
          let words =
            allocated (fun () ->
                while Lean_array.size !a > 4 do
                  a := Lean_array.pop !a
                done)
          in
          check
            (words < (16. *. float_of_int room) +. 4096.)
            "taking %d %s off an array allocates %.0f words" room kind words;
          within ("updating a small array of " ^ kind) ~room
            (allocated (fun () ->
                 for n = 1 to updates do
                   a := Lean_array.pop (Lean_array.push !a (element n));
                   a := Lean_array.set !a (n land 3) (element n)
                 done));
          let a =
            ref (Lean_array.push (Lean_array.create ~capacity:room) (element 0))
          in
          within ("updating an array of one of " ^ kind) ~room
            (allocated (fun () ->
                 for n = 1 to updates do
                   a := Lean_array.set !a 0 (element n)
                 done));
          check
            (Lean_array.size !a = 1 && Lean_array.get !a 0 == element updates
            || Obj.is_block (element 0))
            "an array of one of %s" kind)
        [1000; 100_000])
    ["scalars", Obj.repr; ("blocks", fun n -> Obj.repr (Some n))];
  List.iter
    (fun room ->
      let a = ref (R.lean_mk_empty_byte_array (nat room)) in
      a := R.lean_byte_array_push !a (R.untag 1);
      within "updating a byte array of one byte" ~room
        (allocated (fun () ->
             for n = 1 to updates do
               a := R.lean_byte_array_uset !a (usize 0) (R.untag (n land 255))
             done));
      let a = ref (R.lean_byte_array_replicate (nat room) (R.untag 7)) in
      let words =
        allocated (fun () ->
            for n = room - 1 downto 0 do
              a := R.lean_byte_array_shrink !a (nat n)
            done)
      in
      check
        (Lean_sarray.size !a = 0 && words < (16. *. float_of_int room) +. 4096.)
        "shrinking a byte array of %d by one byte at a time allocates %.0f \
         words"
        room words)
    [1000; 100_000]

(* END *)

let () =
  let seed =
    if Array.length Sys.argv > 1 then int_of_string Sys.argv.(1) else 0
  in
  check_rollovers ();
  check_retention ();
  check_linear_use ();
  check_spare_room ();
  let control = Gc.get () in
  Gc.set { control with minor_heap_size = 4096; space_overhead = 20 };
  List.iter
    (fun (size, steps) ->
      List.iter
        (fun kind -> check_array_model kind ~seed ~size ~steps)
        [Scalars; Blocks; Late; Floats; Mixed];
      check_byte_array_model ~seed ~size ~steps;
      check_float_array_model ~seed ~size ~steps)
    [5, 500; 300, 120; 0, 300];
  Gc.set control
