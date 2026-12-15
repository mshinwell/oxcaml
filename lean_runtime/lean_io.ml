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

(* Input and output for the Lean runtime: see [lean_runtime.ml], which
   includes this module, for the conventions.

   An [IO] action takes the "world", which has no runtime representation and
   so is not passed to the functions here; as a closure (in the fields of a
   stream, for example) it takes a unit value instead. A [BaseIO] action
   returns its result; an [IO] action returns [Ok result] or [Error error],
   which is how Lean's [EST.Out] is laid out. *)

(* Lean's [IO.Error], constructor for constructor. Unboxed fields are stored
   after the others. *)
type io_error =
  | Already_exists of string option * string * int#
  | Other_error of string * int#
  | Resource_busy of string * int#
  | Resource_vanished of string * int#
  | Unsupported_operation of string * int#
  | Hardware_fault of string * int#
  | Unsatisfied_constraints of string * int#
  | Illegal_operation of string * int#
  | Protocol_error of string * int#
  | Time_expired of string * int#
  | Interrupted of string * string * int#
  | No_file_or_directory of string * string * int#
  | Invalid_argument of string option * string * int#
  | Permission_denied of string option * string * int#
  | Resource_exhausted of string option * string * int#
  | Inappropriate_type of string option * string * int#
  | No_such_thing of string option * string * int#
  | Unexpected_eof
  | User_error of string

type 'a io = ('a, io_error) result

external untag : int -> int# = "%untag_int"

external tag : int# -> int = "%tag_int"

external box_nativeint : nativeint_u -> nativeint = "%box_nativeint"

let usize_to_int i =
  let i = Nativeint.to_int (box_nativeint i) in
  if i < 0 then max_int else i

let other_error message : _ io = Error (Other_error (message, untag 0))

(* Errors *)

type error_kind =
  | Already
  | Busy
  | Vanished
  | Unsupported
  | Hardware
  | Unsatisfied
  | Illegal
  | Protocol
  | Timeout
  | Interrupt
  | No_file
  | Invalid
  | Permission
  | Exhausted
  | Inappropriate
  | No_such
  | Other

(* Some [errno] values differ between Linux and macOS. *)
let linux = lazy (Sys.file_exists "/proc/self")

(* For each [Unix.error]: [errno] on macOS and on Linux, libuv's description
   (which Lean uses) and the constructor that Lean's [decode_io_error]
   chooses, after its own translation of some codes into others. *)
let unix_errors : (Unix.error * int * int * string * error_kind) list =
  Unix.
    [ E2BIG, 7, 7, "argument list too long", Exhausted;
      EACCES, 13, 13, "permission denied", Permission;
      EAGAIN, 35, 11, "resource temporarily unavailable", Exhausted;
      EBADF, 9, 9, "bad file descriptor", Invalid;
      EBUSY, 16, 16, "resource busy or locked", Busy;
      ECHILD, 10, 10, "no such process", No_such;
      EDEADLK, 11, 35, "resource busy or locked", Busy;
      EDOM, 33, 33, "invalid argument", Invalid;
      EEXIST, 17, 17, "file already exists", Already;
      EFAULT, 14, 14, "bad address in system call argument", Other;
      EFBIG, 27, 27, "file too large", Permission;
      EINTR, 4, 4, "interrupted system call", Interrupt;
      EINVAL, 22, 22, "invalid argument", Invalid;
      EIO, 5, 5, "i/o error", Hardware;
      EISDIR, 21, 21, "illegal operation on a directory", Inappropriate;
      EMFILE, 24, 24, "too many open files", Exhausted;
      EMLINK, 31, 31, "too many links", Exhausted;
      ENAMETOOLONG, 63, 36, "name too long", Invalid;
      ENFILE, 23, 23, "file table overflow", Exhausted;
      ENODEV, 19, 19, "no such device", Unsupported;
      ENOENT, 2, 2, "no such file or directory", No_file;
      ENOEXEC, 8, 8, "exec format error", Invalid;
      ENOLCK, 77, 37, "resource temporarily unavailable", Exhausted;
      ENOMEM, 12, 12, "not enough memory", Exhausted;
      ENOSPC, 28, 28, "no space left on device", Exhausted;
      ENOSYS, 78, 38, "function not implemented", Unsupported;
      ENOTDIR, 20, 20, "not a directory", Inappropriate;
      ENOTEMPTY, 66, 39, "directory not empty", Unsatisfied;
      ENOTTY, 25, 25, "inappropriate ioctl for device", Illegal;
      ENXIO, 6, 6, "no such device or address", No_such;
      EPERM, 1, 1, "operation not permitted", Permission;
      EPIPE, 32, 32, "broken pipe", Vanished;
      ERANGE, 34, 34, "result too large", Unsupported;
      EROFS, 30, 30, "read-only file system", Permission;
      ESPIPE, 29, 29, "invalid seek", Unsupported;
      ESRCH, 3, 3, "no such process", No_such;
      EXDEV, 18, 18, "cross-device link not permitted", Unsupported;
      EWOULDBLOCK, 35, 11, "resource temporarily unavailable", Exhausted;
      EINPROGRESS, 36, 115, "socket is already connected", Already;
      EALREADY, 37, 114, "connection already in progress", Other;
      ENOTSOCK, 38, 88, "socket operation on non-socket", Invalid;
      EDESTADDRREQ, 39, 89, "destination address required", Invalid;
      EMSGSIZE, 40, 90, "message too long", Exhausted;
      EPROTOTYPE, 41, 91, "protocol wrong type for socket", Protocol;
      ENOPROTOOPT, 42, 92, "protocol not available", Unsupported;
      EPROTONOSUPPORT, 43, 93, "protocol not supported", Protocol;
      ESOCKTNOSUPPORT, 44, 94, "socket type not supported", Other;
      EOPNOTSUPP, 102, 95, "operation not supported on socket", Unsupported;
      EPFNOSUPPORT, 46, 96, "protocol family not supported", Other;
      EAFNOSUPPORT, 47, 97, "address family not supported", Unsupported;
      EADDRINUSE, 48, 98, "address already in use", Busy;
      EADDRNOTAVAIL, 49, 99, "address not available", Unsupported;
      ENETDOWN, 50, 100, "network is down", Vanished;
      ENETUNREACH, 51, 101, "network is unreachable", No_such;
      ENETRESET, 52, 102, "connection reset by peer", Vanished;
      ECONNABORTED, 53, 103, "software caused connection abort", Permission;
      ECONNRESET, 54, 104, "connection reset by peer", Vanished;
      ENOBUFS, 55, 105, "no buffer space available", Exhausted;
      EISCONN, 56, 106, "socket is already connected", Already;
      ENOTCONN, 57, 107, "socket is not connected", Invalid;
      ESHUTDOWN, 58, 108, "cannot send after transport endpoint shutdown",
      Other;
      ETOOMANYREFS, 59, 109, "too many references: cannot splice", Other;
      ETIMEDOUT, 60, 110, "connection timed out", Timeout;
      ECONNREFUSED, 61, 111, "connection refused", No_such;
      EHOSTDOWN, 64, 112, "host is down", Other;
      EHOSTUNREACH, 65, 113, "host is unreachable", No_such;
      ELOOP, 62, 40, "too many symbolic links encountered", Invalid;
      EOVERFLOW, 84, 75, "value too large for defined data type", Other ]

let make_error kind file code details : io_error =
  let code = untag code in
  let name = Option.value file ~default:"" in
  match kind with
  | Already -> Already_exists (file, details, code)
  | Busy -> Resource_busy (details, code)
  | Vanished -> Resource_vanished (details, code)
  | Unsupported -> Unsupported_operation (details, code)
  | Hardware -> Hardware_fault (details, code)
  | Unsatisfied -> Unsatisfied_constraints (details, code)
  | Illegal -> Illegal_operation (details, code)
  | Protocol -> Protocol_error (details, code)
  | Timeout -> Time_expired (details, code)
  | Interrupt -> Interrupted (name, details, code)
  | No_file -> No_file_or_directory (name, details, code)
  | Invalid -> Invalid_argument (file, details, code)
  | Permission -> Permission_denied (file, details, code)
  | Exhausted -> Resource_exhausted (file, details, code)
  | Inappropriate -> Inappropriate_type (file, details, code)
  | No_such -> No_such_thing (file, details, code)
  | Other -> Other_error (details, code)

(* [file] is the name that Lean attaches to the error, if any. *)
let decode_unix_error ?file (error : Unix.error) =
  match error with
  | EUNKNOWNERR code ->
    Other_error (Printf.sprintf "Unknown system error %d" (-code), untag code)
  | _ -> (
    match List.find_opt (fun (e, _, _, _, _) -> e = error) unix_errors with
    | Some (_, macos, linux_code, details, kind) ->
      let code = if Lazy.force linux then linux_code else macos in
      make_error kind file code details
    | None -> Other_error (Unix.error_message error, untag 0))

(* The stdlib reports a failed system call with the C library's [strerror]
   text, from which this table recovers the error. Texts that it does not
   list become [Other_error] with code zero. *)
let strerror_texts =
  Unix.
    [ "Operation not permitted", EPERM;
      "No such file or directory", ENOENT;
      "Interrupted system call", EINTR;
      "Input/output error", EIO;
      "Bad file descriptor", EBADF;
      "Cannot allocate memory", ENOMEM;
      "Permission denied", EACCES;
      "Resource busy", EBUSY;
      "Device or resource busy", EBUSY;
      "File exists", EEXIST;
      "Not a directory", ENOTDIR;
      "Is a directory", EISDIR;
      "Invalid argument", EINVAL;
      "Too many open files", EMFILE;
      "File too large", EFBIG;
      "No space left on device", ENOSPC;
      "Illegal seek", ESPIPE;
      "Read-only file system", EROFS;
      "Broken pipe", EPIPE;
      "Too many levels of symbolic links", ELOOP;
      "File name too long", ENAMETOOLONG;
      "Directory not empty", ENOTEMPTY ]

let strip_prefix prefix s =
  let n = String.length prefix in
  if String.length s >= n && String.sub s 0 n = prefix
  then Some (String.sub s n (String.length s - n))
  else None

(* [message] is the text of a [Sys_error], which may start with a file name
   and a colon. *)
let decode_error ?file message =
  let message =
    match file with
    | None -> message
    | Some file -> (
      match strip_prefix (file ^ ": ") message with
      | Some rest -> rest
      | None -> message)
  in
  let message =
    match String.rindex_opt message ':' with
    | Some i when not (List.mem_assoc message strerror_texts) ->
      String.trim (String.sub message (i + 1) (String.length message - i - 1))
    | _ -> message
  in
  match List.assoc_opt message strerror_texts with
  | Some error -> decode_unix_error ?file error
  | None -> Other_error (message, untag 0)

let[@inline] protect ?file f : _ io =
  match f () with
  | result -> Ok result
  | exception Sys_error message -> Error (decode_error ?file message)
  | exception Unix.Unix_error (error, _, _) ->
    Error (decode_unix_error ?file error)
  | exception End_of_file -> Error Unexpected_eof

(* References *)

let[@inline] lean_st_mk_ref (a : Obj.t) = ref a

let[@inline] lean_st_ref_get (r : Obj.t ref) = !r

let[@inline] lean_st_ref_put (r : Obj.t ref) (a : Obj.t) = r := a

(* There is no ownership to take. *)
let[@inline] lean_st_ref_take (r : Obj.t ref) = !r

let[@inline] lean_st_ref_ptr_eq (a : Obj.t ref) (b : Obj.t ref) =
  untag (Bool.to_int (a == b))

let[@inline] lean_st_ref_swap (r : Obj.t ref) (a : Obj.t) =
  let old = !r in
  r := a;
  old

(* Streams: Lean's [IO.FS.Stream], field for field. *)

type stream =
  { flush : unit -> unit io;
    read : nativeint -> unit -> Lean_sarray.Byte_array.t io;
    write : Lean_sarray.Byte_array.t -> unit -> unit io;
    get_line : unit -> string io;
    put_str : string -> unit -> unit io;
    is_tty : unit -> bool
  }

(* Called before reading from a channel that may block. *)
let no_wait () = ()

(* A line with its terminator, or what is left at the end of the input. *)
let input_line_raw ?(wait = no_wait) channel =
  wait ();
  let buffer = Buffer.create 80 in
  let rec loop () =
    match In_channel.input_char channel with
    | None -> ()
    | Some c ->
      Buffer.add_char buffer c;
      if c <> '\n' then loop ()
  in
  loop ();
  Buffer.contents buffer

(* Like [fread], reads until there are [count] bytes or the input ends. *)
let read_bytes ?(wait = no_wait) channel count =
  let buffer = Bytes.create count in
  let rec loop read =
    if read = count
    then read
    else (
      wait ();
      match In_channel.input channel buffer read (count - read) with
      | 0 -> read
      | n -> loop (read + n))
  in
  let read = loop 0 in
  Lean_sarray.Byte_array.of_buffer
    (if read = count then buffer else Bytes.sub buffer 0 read)

let output_byte_array channel bytes =
  Out_channel.output channel
    (Lean_sarray.Byte_array.buffer bytes)
    0 (Lean_sarray.size bytes)

let unsupported () : _ io =
  Error (Unsupported_operation ("unsupported operation", untag 0))

let output_stream channel =
  { flush = (fun () -> protect (fun () -> Out_channel.flush channel));
    read = (fun _ () -> unsupported ());
    write =
      (fun bytes () ->
        protect (fun () -> output_byte_array channel bytes));
    get_line = (fun () -> unsupported ());
    put_str =
      (fun string () ->
        protect (fun () -> Out_channel.output_string channel string));
    is_tty = (fun () -> Out_channel.isatty channel)
  }

(* As C's line-buffered standard output does, standard output is flushed
   before reading from standard input, so that prompts appear. *)
let input_stream channel =
  let before () = Out_channel.flush Out_channel.stdout in
  { flush = (fun () -> Ok ());
    read =
      (fun count () ->
        protect (fun () ->
            before ();
            read_bytes channel (Nativeint.to_int count)));
    write = (fun _ () -> unsupported ());
    get_line =
      (fun () ->
        protect (fun () ->
            before ();
            input_line_raw channel));
    put_str = (fun _ () -> unsupported ());
    is_tty = (fun () -> In_channel.isatty channel)
  }

let stdin_stream = ref (input_stream In_channel.stdin)

let stdout_stream = ref (output_stream Out_channel.stdout)

let stderr_stream = ref (output_stream Out_channel.stderr)

let lean_get_stdin () = !stdin_stream

let lean_get_stdout () = !stdout_stream

let lean_get_stderr () = !stderr_stream

let[@inline] set stream_ref stream =
  let old = !stream_ref in
  stream_ref := stream;
  old

let lean_get_set_stdin stream = set stdin_stream stream

let lean_get_set_stdout stream = set stdout_stream stream

let lean_get_set_stderr stream = set stderr_stream stream

(* Handles: Lean's [IO.FS.Handle]. A handle has an input channel if it can
   read and an output channel if it can write, each with its own file
   descriptor, so a handle that does both keeps the two positions together
   itself: [reading] says which channel has the current one.

   Lean closes a handle (flushing it) as soon as it is unreachable, which
   programs rely on (to read back a file written with [IO.FS.withFile], for
   example, or to let a child process see the end of its input). There is no
   reference counting here, so writes are flushed immediately instead, and
   the channels are closed when the handle is collected. [pipe] is set for
   the ends of the pipes to and from child processes. *)

type handle =
  { input : In_channel.t option;
    output : Out_channel.t option;
    mutable reading : bool;
    pipe : bool
  }

(* The number of open pipes to the standard input of child processes. *)
let child_inputs = ref 0

let close handle =
  Option.iter In_channel.close_noerr handle.input;
  Option.iter
    (fun output ->
      if handle.pipe then decr child_inputs;
      Out_channel.close_noerr output)
    handle.output

let make_handle ?(pipe = false) ~input ~output () =
  let handle = { input; output; reading = true; pipe } in
  if pipe && Option.is_some output then incr child_inputs;
  Gc.finalise close handle;
  handle

(* Before reading from a child process blocks while a pipe to the input of
   a child is open, the pipes that are unreachable are closed by collecting
   them: the child may be waiting for the end of its input. *)
let wait_for_pipe channel () =
  if !child_inputs > 0
  then
    match Unix.select [Unix.descr_of_in_channel channel] [] [] 0. with
    | [], _, _ -> Gc.full_major ()
    | _ -> ()
    | exception Unix.Unix_error _ -> ()

let bad_file_descriptor () : _ io =
  Error (Invalid_argument (None, "bad file descriptor", untag 9))

let open_handle path ~input ~output =
  let open_input () =
    if input
    then Some (In_channel.open_gen [Open_rdonly; Open_binary] 0 path)
    else None
  in
  let open_output flags () =
    Option.map
      (fun flags ->
        Out_channel.open_gen (Open_wronly :: Open_binary :: flags) 0o666 path)
      flags
  in
  protect ~file:path (fun () ->
      let input = open_input () in
      let output =
        match open_output output () with
        | output -> output
        | exception e ->
          Option.iter In_channel.close_noerr input;
          raise e
      in
      make_handle ~input ~output ())

(* [Handle.mk]: the modes are [read], [write], [writeNew], [readWrite] and
   [append]. *)
let lean_io_prim_handle_mk path mode =
  match tag mode with
  | 0 -> open_handle path ~input:true ~output:None
  | 1 -> open_handle path ~input:false ~output:(Some [Open_creat; Open_trunc])
  | 2 ->
    open_handle path ~input:false
      ~output:(Some [Open_creat; Open_trunc; Open_excl])
  | 3 -> open_handle path ~input:true ~output:(Some [])
  | _ -> open_handle path ~input:false ~output:(Some [Open_creat; Open_append])

(* Moves the input channel to [pos], discarding what it has buffered, which
   the output channel may have overwritten. Seeking within the buffer would
   keep it, so first seek beyond it. *)
let resync_input channel pos =
  In_channel.seek channel (Int64.add pos (Int64.of_int 65537));
  In_channel.seek channel pos

let input_of handle f : _ io =
  match handle.input with
  | None -> bad_file_descriptor ()
  | Some input ->
    protect (fun () ->
        (match handle.output with
        | Some output when not handle.reading ->
          Out_channel.flush output;
          resync_input input (Out_channel.pos output)
        | _ -> ());
        handle.reading <- true;
        let wait = if handle.pipe then wait_for_pipe input else no_wait in
        f ~wait input)

let output_of handle f : _ io =
  match handle.output with
  | None -> bad_file_descriptor ()
  | Some output ->
    protect (fun () ->
        (match handle.input with
        | Some input when handle.reading ->
          Out_channel.seek output (In_channel.pos input)
        | _ -> ());
        handle.reading <- false;
        f output;
        Out_channel.flush output)

let position handle =
  match handle.input, handle.output with
  | Some input, _ when handle.reading -> In_channel.pos input
  | _, Some output -> Out_channel.pos output
  | Some input, None -> In_channel.pos input
  | None, None -> 0L

(* A file descriptor of the handle, that of the output if [output]. *)
let descriptor ~output handle =
  match handle.input, handle.output with
  | _, Some channel when output -> Unix.descr_of_out_channel channel
  | Some channel, _ -> Unix.descr_of_in_channel channel
  | None, Some channel -> Unix.descr_of_out_channel channel
  | None, None -> raise (Unix.Unix_error (Unix.EBADF, "", ""))

let lean_io_prim_handle_read handle count =
  input_of handle (fun ~wait input ->
      read_bytes ~wait input (usize_to_int count))

let lean_io_prim_handle_get_line handle =
  input_of handle (fun ~wait input -> input_line_raw ~wait input)

let lean_io_prim_handle_write handle bytes =
  output_of handle (fun output -> output_byte_array output bytes)

let lean_io_prim_handle_put_str handle string =
  output_of handle (fun output -> Out_channel.output_string output string)

let lean_io_prim_handle_flush handle =
  protect (fun () -> Option.iter Out_channel.flush handle.output)

let lean_io_prim_handle_rewind handle =
  protect (fun () ->
      Option.iter (fun output -> Out_channel.seek output 0L) handle.output;
      Option.iter (fun input -> resync_input input 0L) handle.input;
      handle.reading <- true)

(* [ftruncate] at the current position. *)
let lean_io_prim_handle_truncate handle =
  protect (fun () ->
      Option.iter Out_channel.flush handle.output;
      let pos = position handle in
      Unix.LargeFile.ftruncate (descriptor ~output:true handle) pos;
      Option.iter (fun input -> resync_input input pos) handle.input)

let lean_io_prim_handle_is_tty handle =
  let tty =
    match handle.input, handle.output with
    | Some input, _ -> In_channel.isatty input
    | None, Some output -> Out_channel.isatty output
    | None, None -> false
  in
  untag (Bool.to_int tty)

(* Lean uses [flock]; [Unix] only has [lockf], whose locks belong to the
   process rather than to the handle and are released when any descriptor
   of the file is closed. An exclusive lock needs a handle that can write
   and a shared one a handle that can read. The whole file is locked, from
   offset zero. *)
let lock handle command =
  let fd =
    descriptor
      ~output:
        (match command with
        | Unix.F_RLOCK | Unix.F_TRLOCK -> false
        | _ -> true)
      handle
  in
  let pos = Unix.LargeFile.lseek fd 0L SEEK_CUR in
  ignore (Unix.LargeFile.lseek fd 0L SEEK_SET : int64);
  Fun.protect
    ~finally:(fun () -> ignore (Unix.LargeFile.lseek fd pos SEEK_SET : int64))
    (fun () -> Unix.lockf fd command 0)

let lean_io_prim_handle_lock handle exclusive : unit io =
  protect (fun () ->
      lock handle (if tag exclusive <> 0 then Unix.F_LOCK else Unix.F_RLOCK))

let lean_io_prim_handle_try_lock handle exclusive : bool io =
  match
    lock handle (if tag exclusive <> 0 then Unix.F_TLOCK else Unix.F_TRLOCK)
  with
  | () -> Ok true
  | exception Unix.Unix_error ((EAGAIN | EACCES), _, _) -> Ok false
  | exception Unix.Unix_error (error, _, _) -> Error (decode_unix_error error)

let lean_io_prim_handle_unlock handle : unit io =
  protect (fun () -> lock handle Unix.F_ULOCK)

(* Files and directories *)

let lean_io_remove_file path = protect ~file:path (fun () -> Sys.remove path)

let lean_io_create_dir path =
  protect ~file:path (fun () -> Sys.mkdir path 0o777)

let lean_io_remove_dir path = protect ~file:path (fun () -> Sys.rmdir path)

let lean_io_rename source target =
  protect ~file:(source ^ " and/or " ^ target) (fun () ->
      Sys.rename source target)

(* Lean renames without replacing, atomically. [Unix] has no such call, so
   a file is linked to its new name, which fails if that exists, then
   unlinked from its old one. Anything else, or a file on a file system
   without links, is checked for and then renamed, which is not atomic. *)
let lean_io_rename_if_new source target =
  let file = source ^ " and/or " ^ target in
  let check_and_rename () =
    match Unix.LargeFile.lstat target with
    | _ -> raise (Unix.Unix_error (EEXIST, "rename", target))
    | exception Unix.Unix_error (ENOENT, _, _) -> Unix.rename source target
  in
  protect ~file (fun () ->
      match (Unix.LargeFile.lstat source).st_kind with
      | S_REG -> (
        match Unix.link source target with
        | () -> Unix.unlink source
        | exception Unix.Unix_error ((EPERM | EOPNOTSUPP | ENOSYS), _, _) ->
          check_and_rename ())
      | _ -> check_and_rename ())

let lean_io_hard_link source target =
  protect ~file:source (fun () -> Unix.link source target)

let lean_chmod path mode =
  protect ~file:path (fun () -> Unix.chmod path (tag mode))

(* [IO.FS.DirEntry]s, as root and file name, in the order of [readdir];
   [lean_runtime.ml] makes the array. *)
let read_dir_entries path =
  protect ~file:path (fun () ->
      Array.to_list (Array.map (fun name -> path, name) (Sys.readdir path)))

let lean_io_current_dir () = protect (fun () -> Sys.getcwd ())

(* As in Lean, any failure is reported as no such file. *)
let realpath path =
  match Unix.realpath path with
  | result -> Ok result
  | exception Unix.Unix_error _ ->
    Error (No_file_or_directory (path, "", untag 2))

let lean_io_realpath path = realpath path

let lean_io_app_path () =
  match realpath Sys.executable_name with
  | Ok _ as path -> path
  | Error _ ->
    Error
      (User_error "failed to resolve symbolic links when locating application")

(* Lean's [IO.FS.SystemTime] and [IO.FS.Metadata]: [Int] seconds and
   [UInt32] nanoseconds; the file type is [dir], [file], [symlink] or
   [other]. *)
type system_time =
  { sec : Lean_nat.lean_int;
    nsec : int#
  }

type metadata =
  { accessed : system_time;
    modified : system_time;
    byte_size : int64_u;
    num_links : int64_u;
    file_type : int#
  }

external unbox_int64 : int64 -> int64_u = "%unbox_int64"

(* Times are rounded to what a [float] holds, about a tenth of a
   microsecond. *)
let system_time t =
  let sec = Float.floor t in
  let nsec = Int.min (Float.to_int ((t -. sec) *. 1e9)) 999_999_999 in
  { sec = Lean_nat.int_of_int (Float.to_int sec); nsec = untag nsec }

let metadata ~lstat path =
  protect ~file:path (fun () ->
      let stat = if lstat then Unix.LargeFile.lstat else Unix.LargeFile.stat in
      let st = stat path in
      let file_type =
        match st.st_kind with S_DIR -> 0 | S_REG -> 1 | S_LNK -> 2 | _ -> 3
      in
      { accessed = system_time st.st_atime;
        modified = system_time st.st_mtime;
        byte_size = unbox_int64 st.st_size;
        num_links = unbox_int64 (Int64.of_int st.st_nlink);
        file_type = untag file_type
      })

let lean_io_metadata path = metadata ~lstat:false path

let lean_io_symlink_metadata path = metadata ~lstat:true path

let temp_dir_name () = Filename.get_temp_dir_name ()

let lean_io_create_tempfile () =
  match
    protect (fun () ->
        Filename.temp_file ~temp_dir:(temp_dir_name ()) "tmp." "")
  with
  | Error _ as error -> error
  | Ok path -> (
    match open_handle path ~input:true ~output:(Some []) with
    | Ok handle -> Ok (handle, path)
    | Error _ as error -> error)

let lean_io_create_tempdir () =
  let random = Random.State.make_self_init () in
  let rec attempt tries =
    let name =
      Printf.sprintf "tmp.%08x" (Random.State.bits random land 0xffff_ffff)
    in
    let path = Filename.concat (temp_dir_name ()) name in
    match Sys.mkdir path 0o700 with
    | () -> Ok path
    | exception Sys_error _ when tries > 0 && Sys.file_exists path ->
      attempt (tries - 1)
    | exception Sys_error message -> Error (decode_error message)
  in
  attempt 100

(* The environment, the clock, randomness and exiting *)

let lean_io_getenv name =
  if name = "" || String.contains name '=' || String.contains name '\000'
  then None
  else Sys.getenv_opt name

(* [Unix] has no monotonic clock: this is the time of day, in
   microseconds, prevented from going backwards. *)
let last_time = ref 0.

let now () =
  let t = Unix.gettimeofday () in
  if t > !last_time then last_time := t;
  !last_time

let now_nanos () = Float.to_int (now () *. 1e9)

let lean_io_mono_nanos_now () = Lean_nat.nat_of_int (now_nanos ())

let lean_io_mono_ms_now () = Lean_nat.nat_of_int (now_nanos () / 1_000_000)

let lean_io_get_random_bytes count =
  let count = usize_to_int count in
  if count = 0
  then Ok (Lean_sarray.Byte_array.create ~capacity:0)
  else
    protect ~file:"/dev/urandom" (fun () ->
        In_channel.with_open_bin "/dev/urandom" (fun input ->
            let bytes = read_bytes input count in
            if Lean_sarray.size bytes < count then raise End_of_file;
            bytes))

(* [IO.sleep] and [dbgSleep]: at least [ms] milliseconds by the clock of
   [lean_io_mono_ms_now]. *)
let lean_dbg_sleep ms (f : unit -> 'a) =
  let until = now_nanos () + (tag ms * 1_000_000) in
  let rec wait () =
    let left = until - now_nanos () in
    if left > 0
    then (
      (try Unix.sleepf (Float.of_int left /. 1e9)
       with Unix.Unix_error (EINTR, _, _) -> ());
      wait ())
  in
  wait ();
  f ()

let lean_io_timeit message (f : unit -> 'a io) =
  let start = now () in
  let result = f () in
  let seconds = now () -. start in
  Out_channel.flush Out_channel.stdout;
  if seconds < 1.
  then Printf.eprintf "%s %.3gms\n%!" message (seconds *. 1e3)
  else Printf.eprintf "%s %.3gs\n%!" message seconds;
  result

(* Allocations are not profiled. *)
let lean_io_allocprof (_message : string) (f : unit -> 'a io) = f ()

let initializing = ref true

let lean_io_mark_end_initialization () = initializing := false

let lean_io_initializing () = untag (Bool.to_int !initializing)

(* There are no heartbeats, which count allocations in Lean. *)
let lean_io_get_num_heartbeats () = Lean_nat.nat_of_int 0

let lean_io_set_heartbeats (_ : Lean_nat.nat) = ()

let lean_io_process_get_current_dir () = lean_io_current_dir ()

let lean_io_process_set_current_dir path =
  protect ~file:path (fun () -> Sys.chdir path)

let lean_io_process_get_pid () = untag (Unix.getpid ())

(* [Unix] has no [gettid]: this is the process identifier, which is that of
   the main thread on Linux. *)
let lean_io_get_tid () = unbox_int64 (Int64.of_int (Unix.getpid ()))

(* Child processes: Lean's [IO.Process.StdioConfig], whose fields are
   [piped], [inherit] or [null], and [IO.Process.Child], with the process
   after the three fields that Lean sees. A stream that is not [piped] is
   [()] there.

   As tasks run when they are created, [IO.Process.output] reads standard
   output to the end before standard error: a child that fills the pipe of
   its standard error first (about 64KiB) waits for ever. *)

type stdio_config =
  { stdin_mode : int#;
    stdout_mode : int#;
    stderr_mode : int#
  }

type process =
  { pid : int;
    group : bool;
    mutable exit_code : int option
  }

type child =
  { child_stdin : Obj.t;
    child_stdout : Obj.t;
    child_stderr : Obj.t;
    process : process
  }

(* Lean ignores [SIGPIPE], so that writing to a child that has exited is an
   error rather than the end of the program. *)
let ignore_sigpipe = lazy (Sys.Safe.set_signal Sys.sigpipe Signal_ignore)

let is_env_var_name name = name <> "" && not (String.contains name '=')

(* The environment of the child, from that of this process if [inherit],
   with [changes] made. *)
let child_environment ~from_parent changes =
  let split entry =
    match String.index_opt entry '=' with
    | Some i ->
      ( String.sub entry 0 i,
        String.sub entry (i + 1) (String.length entry - i - 1) )
    | None -> entry, ""
  in
  let base =
    if from_parent
    then List.map split (Array.to_list (Unix.environment ()))
    else []
  in
  let vars =
    List.fold_left
      (fun vars (name, value) ->
        if not (is_env_var_name name)
        then vars
        else
          let vars = List.filter (fun (n, _) -> n <> name) vars in
          match value with Some v -> vars @ [name, v] | None -> vars)
      base changes
  in
  Array.of_list (List.map (fun (n, v) -> n ^ "=" ^ v) vars)

(* Runs in the child, after [fork]: never returns. A failure is sent to the
   parent through [report]. *)
let exec_child ~report ~(ends : Unix.file_descr option array) ~modes ~cmd
    ~args ~cwd ~env ~setsid =
  match
    Array.iteri
      (fun i mode ->
        let target = [| Unix.stdin; Unix.stdout; Unix.stderr |].(i) in
        match mode, ends.(i) with
        | 0, Some fd -> Unix.dup2 ~cloexec:false fd target
        | 2, _ ->
          let flags = if i = 0 then [Unix.O_RDONLY] else [Unix.O_WRONLY] in
          let fd = Unix.openfile "/dev/null" flags 0 in
          Unix.dup2 ~cloexec:false fd target;
          Unix.close fd
        | _ -> ())
      modes;
    Option.iter Unix.chdir cwd;
    if setsid then ignore (Unix.setsid () : int);
    Sys.Safe.set_signal Sys.sigpipe Signal_default;
    let argv = Array.of_list (cmd :: args) in
    match env with
    | None -> Unix.execvp cmd argv
    | Some env -> Unix.execvpe cmd argv env
  with
  | _ -> Unix._exit 127
  | exception Unix.Unix_error (error, _, _) ->
    let message = Marshal.to_bytes (error : Unix.error) [] in
    (try ignore (Unix.write report message 0 (Bytes.length message) : int)
     with Unix.Unix_error _ -> ());
    Unix._exit 127
  | exception _ -> Unix._exit 127

let rec read_all fd buffer chunk =
  match Unix.read fd chunk 0 (Bytes.length chunk) with
  | 0 -> Buffer.contents buffer
  | n ->
    Buffer.add_subbytes buffer chunk 0 n;
    read_all fd buffer chunk
  | exception Unix.Unix_error (EINTR, _, _) -> read_all fd buffer chunk

let rec waitpid flags pid =
  try Unix.waitpid flags pid
  with Unix.Unix_error (EINTR, _, _) -> waitpid flags pid

(* As in Lean, the error is about the working directory if that is not a
   directory, and about the command otherwise. *)
let spawn_error ~cmd ~cwd error =
  let cwd_error =
    match cwd with
    | None -> None
    | Some dir -> (
      match (Unix.stat dir).st_kind with
      | S_DIR -> None
      | _ -> Some (dir, Unix.ENOTDIR)
      | exception Unix.Unix_error (e, _, _) -> Some (dir, e))
  in
  match cwd_error with
  | Some (dir, e) -> decode_unix_error ~file:dir e
  | None -> decode_unix_error ~file:cmd error

let nul_error s =
  Invalid_argument (Some s, "string contains NUL bytes", untag 22)

let close_noerr fd = try Unix.close fd with Unix.Unix_error _ -> ()

(* The parent's end of a pipe to or from stream [i] of a child, as a handle;
   [()] if the stream is not piped. *)
let parent_stream i = function
  | None -> Obj.repr ()
  | Some fd when i = 0 ->
    Obj.repr
      (make_handle ~pipe:true ~input:None
         ~output:(Some (Unix.out_channel_of_descr fd))
         ())
  | Some fd ->
    Obj.repr
      (make_handle ~pipe:true
         ~input:(Some (Unix.in_channel_of_descr fd))
         ~output:None ())

(* [IO.Process.spawn], with [args] and [env] as lists. *)
let spawn config ~cmd ~args ~cwd ~env ~inherit_env ~setsid : child io =
  let strings =
    (cmd :: args) @ Option.to_list cwd
    @ List.concat_map (fun (n, v) -> n :: Option.to_list v) env
  in
  let modes =
    [| tag config.stdin_mode; tag config.stdout_mode; tag config.stderr_mode |]
  in
  (* Pipes [0] to [2] are for the piped streams: the child reads from the
     first end of that of its standard input and writes to the second end of
     the others. The child reports a failure to run the command on the
     last pipe. *)
  let pipes = Array.make 4 None in
  let child_end i =
    Option.map (fun (r, w) -> if i = 0 then r else w) pipes.(i)
  in
  let parent_end i =
    Option.map (fun (r, w) -> if i = 0 then w else r) pipes.(i)
  in
  let start () =
    Array.iteri
      (fun i mode ->
        if mode = 0 then pipes.(i) <- Some (Unix.pipe ~cloexec:true ()))
      modes;
    pipes.(3) <- Some (Unix.pipe ~cloexec:true ());
    let env =
      if inherit_env && env = []
      then None
      else Some (child_environment ~from_parent:inherit_env env)
    in
    Out_channel.flush Out_channel.stdout;
    Out_channel.flush Out_channel.stderr;
    match Unix.fork () with
    | 0 ->
      exec_child
        ~report:(Option.get (child_end 3))
        ~ends:(Array.init 3 child_end) ~modes ~cmd ~args ~cwd ~env ~setsid
    | pid -> pid
  in
  let finish pid =
    for i = 0 to 3 do
      Option.iter close_noerr (child_end i)
    done;
    let report = Option.get (parent_end 3) in
    let failure = read_all report (Buffer.create 64) (Bytes.create 64) in
    close_noerr report;
    if failure = ""
    then
      Ok
        { child_stdin = parent_stream 0 (parent_end 0);
          child_stdout = parent_stream 1 (parent_end 1);
          child_stderr = parent_stream 2 (parent_end 2);
          process = { pid; group = setsid; exit_code = None }
        }
    else (
      ignore (waitpid [] pid : int * Unix.process_status);
      for i = 0 to 2 do
        Option.iter close_noerr (parent_end i)
      done;
      Error (spawn_error ~cmd ~cwd (Marshal.from_string failure 0)))
  in
  match List.find_opt (fun s -> String.contains s '\000') strings with
  | Some s -> Error (nul_error s)
  | None -> (
    Lazy.force ignore_sigpipe;
    match protect start with
    | Ok pid -> (
      match finish pid with
      | result -> result
      | exception Unix.Unix_error (error, _, _) ->
        Error (decode_unix_error error))
    | Error _ as error ->
      Array.iter
        (Option.iter (fun (r, w) ->
             close_noerr r;
             close_noerr w))
        pipes;
      error)

(* Codes of the signals that [Sys] names, on macOS and on Linux. *)
let signals =
  Sys.
    [ sighup, 1, 1; sigint, 2, 2; sigquit, 3, 3; sigill, 4, 4;
      sigtrap, 5, 5; sigabrt, 6, 6; sigbus, 10, 7; sigfpe, 8, 8;
      sigkill, 9, 9; sigusr1, 30, 10; sigsegv, 11, 11; sigusr2, 31, 12;
      sigpipe, 13, 13; sigalrm, 14, 14; sigterm, 15, 15; sigchld, 20, 17;
      sigcont, 19, 18; sigstop, 17, 19; sigtstp, 18, 20; sigttin, 21, 21;
      sigttou, 22, 22; sigurg, 16, 23; sigxcpu, 24, 24; sigxfsz, 25, 25;
      sigvtalrm, 26, 26; sigprof, 27, 27; sigsys, 12, 31 ]

let signal_code signal =
  match List.find_opt (fun (s, _, _) -> s = signal) signals with
  | Some (_, macos, linux_code) ->
    if Lazy.force linux then linux_code else macos
  | None -> signal

(* As in Lean, a child killed by a signal exits with 128 plus its code. *)
let exit_code (status : Unix.process_status) =
  match status with
  | WEXITED code -> code
  | WSIGNALED signal | WSTOPPED signal -> 128 + signal_code signal

let lean_io_process_child_wait (_ : stdio_config) child : int io =
  let process = child.process in
  match process.exit_code with
  | Some code -> Ok code
  | None ->
    protect (fun () ->
        let _, status = waitpid [] process.pid in
        let code = exit_code status in
        process.exit_code <- Some code;
        code)

let lean_io_process_child_try_wait (_ : stdio_config) child : int option io =
  let process = child.process in
  match process.exit_code with
  | Some _ as code -> Ok code
  | None ->
    protect (fun () ->
        match waitpid [WNOHANG] process.pid with
        | 0, _ -> None
        | _, status ->
          let code = exit_code status in
          process.exit_code <- Some code;
          Some code)

(* A process group is signalled even after its leader has exited; a
   process that has exited and been waited for is not. *)
let lean_io_process_child_kill (_ : stdio_config) child force : unit io =
  let process = child.process in
  let signal = if tag force <> 0 then Sys.sigkill else Sys.sigterm in
  match process.group, process.exit_code with
  | false, Some _ -> Ok ()
  | group, _ -> (
    let pid = if group then -process.pid else process.pid in
    match Unix.kill pid signal with
    | () -> Ok ()
    | exception Unix.Unix_error (ESRCH, _, _) -> Ok ()
    | exception Unix.Unix_error (error, _, _) ->
      Error (decode_unix_error error))

let lean_io_process_child_pid (_ : stdio_config) child =
  untag child.process.pid

let lean_io_process_child_take_stdin (_ : stdio_config) child =
  Ok (child.child_stdin, { child with child_stdin = Obj.repr () })

(* [exit] flushes the channels, as C's [exit] flushes [stdio]. *)
let lean_io_exit code = exit (tag code)

external sys_exit : int -> 'a = "caml_sys_exit"

let lean_io_force_exit code = sys_exit (tag code)

(* Tasks. Each task is run to completion when it is created, so no task is
   ever cancelled and the priorities and the [sync] flags make no
   difference. The exception is the task of a promise, which is finished by
   resolving the promise: until then, tasks made from it wait for it, and
   getting its value fails, as nothing else can be running that would
   resolve it. A promise that is dropped is never resolved.

   A finished task is Lean's [Task.pure], a block of one field. A task that
   was made waiting has more fields, the first being its value once it has
   one. *)

type 'a task = { value : 'a }

type 'a waiting_task =
  { mutable result : 'a;
    mutable waiting : ('a -> unit) list;
    mutable finished : bool
  }

type 'a task_state =
  | Finished of 'a
  | Waiting of 'a waiting_task

let[@inline] task_state (t : 'a task) =
  if Obj.size (Obj.repr t) = 1
  then Finished t.value
  else
    let w : 'a waiting_task = Obj.magic t in
    if w.finished then Finished w.result else Waiting w

let new_waiting_task () : 'a task =
  Obj.magic { result = Obj.repr 0; waiting = []; finished = false }

let finish_task (t : 'a task) (value : 'a) =
  match task_state t with
  | Finished _ -> ()
  | Waiting w ->
    let waiting = List.rev w.waiting in
    w.result <- value;
    w.finished <- true;
    w.waiting <- [];
    List.iter (fun k -> k value) waiting

(** Calls [k] on the value of [t] when it has one, and returns the task that
    [k] finishes. *)
let task_then (t : 'a task) (k : 'a -> 'b task) : 'b task =
  match task_state t with
  | Finished value -> k value
  | Waiting w ->
    let result = new_waiting_task () in
    let forward value =
      let next = k value in
      match task_state next with
      | Finished value -> finish_task result value
      | Waiting w -> w.waiting <- finish_task result :: w.waiting
    in
    w.waiting <- forward :: w.waiting;
    result

let task_get (t : 'a task) =
  match task_state t with
  | Finished value -> value
  | Waiting _ ->
    failwith "Lean runtime: waiting for a promise that is never resolved"

let lean_task_pure value = { value }

let lean_task_spawn (f : unit -> 'a) (_prio : Lean_nat.nat) = { value = f () }

let lean_task_get t = task_get t

let lean_task_get_own t = task_get t

let lean_task_map f t (_prio : Lean_nat.nat) (_sync : int#) =
  task_then t (fun value -> { value = f value })

let lean_task_bind t f (_prio : Lean_nat.nat) (_sync : int#) = task_then t f

let lean_io_as_task (act : unit -> 'a) (_prio : Lean_nat.nat) =
  { value = act () }

let lean_io_map_task f t (_prio : Lean_nat.nat) (_sync : int#) =
  task_then t (fun value -> { value = f value () })

let lean_io_bind_task t f (_prio : Lean_nat.nat) (_sync : int#) =
  task_then t (fun value -> f value ())

let lean_io_wait t = task_get t

let lean_io_wait_any tasks =
  let finished t =
    match task_state t with Finished value -> Some value | Waiting _ -> None
  in
  match List.find_map finished tasks, tasks with
  | Some value, _ -> value
  | None, [] -> failwith "Lean runtime: IO.waitAny of no tasks"
  | None, t :: _ -> task_get t

let lean_io_cancel (_ : _ task) = ()

(* [IO.TaskState]: waiting or finished. *)
let lean_io_get_task_state t =
  match task_state t with Finished _ -> untag 2 | Waiting _ -> untag 0

(* Promises. A promise is the task that it resolves, whose value is
   optional. *)

let lean_io_promise_new () : Obj.t option task = new_waiting_task ()

let lean_io_promise_resolve (value : Obj.t) (promise : Obj.t option task) =
  finish_task promise (Some value)

let lean_io_promise_result_opt (promise : Obj.t option task) = promise

let lean_option_get_or_block (value : Obj.t option) =
  match value with
  | Some value -> value
  | None ->
    failwith
      "PANIC: Promise.result!: promise has been dropped without ever being \
       resolved"

let lean_io_check_canceled () = untag 0

(* Module initialisation *)

(* Not a function of Lean's runtime: the compiler calls it on the result of
   each action run when a module is initialised. *)
let describe_error (error : io_error) =
  let with_file file details =
    match file with None -> details | Some file -> file ^ ": " ^ details
  in
  match error with
  | Other_error (details, _)
  | Resource_busy (details, _)
  | Resource_vanished (details, _)
  | Unsupported_operation (details, _)
  | Hardware_fault (details, _)
  | Unsatisfied_constraints (details, _)
  | Illegal_operation (details, _)
  | Protocol_error (details, _)
  | Time_expired (details, _)
  | User_error details ->
    details
  | Interrupted (file, details, _) | No_file_or_directory (file, details, _) ->
    with_file (Some file) details
  | Already_exists (file, details, _)
  | Invalid_argument (file, details, _)
  | Permission_denied (file, details, _)
  | Resource_exhausted (file, details, _)
  | Inappropriate_type (file, details, _)
  | No_such_thing (file, details, _) ->
    with_file file details
  | Unexpected_eof -> "end of file"

let lean_run_init (result : Obj.t io) =
  match result with
  | Ok value -> value
  | Error error ->
    failwith
      ("Lean runtime: a module initialiser failed: " ^ describe_error error)
