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
  | Invalid
  | Interrupt
  | No_file
  | Permission
  | Exhausted
  | Inappropriate

(* Some [errno] values differ between Linux and macOS. *)
let linux = lazy (Sys.file_exists "/proc/self")

(* The stdlib reports a failed system call with the C library's [strerror]
   text: this table recovers [errno], libuv's description (which Lean uses)
   and the constructor that Lean's [decode_io_error] would choose. Errors that
   it does not list become [Other_error] with code zero. *)
let errors =
  [ "Operation not permitted", 1, 1, "operation not permitted", Permission;
    "No such file or directory", 2, 2, "no such file or directory", No_file;
    "Interrupted system call", 4, 4, "interrupted system call", Interrupt;
    "Input/output error", 5, 5, "i/o error", Hardware;
    "Bad file descriptor", 9, 9, "bad file descriptor", Invalid;
    "Cannot allocate memory", 12, 12, "not enough memory", Exhausted;
    "Permission denied", 13, 13, "permission denied", Permission;
    "Resource busy", 16, 16, "resource busy or locked", Busy;
    "Device or resource busy", 16, 16, "resource busy or locked", Busy;
    "File exists", 17, 17, "file already exists", Already;
    "Not a directory", 20, 20, "not a directory", Inappropriate;
    "Is a directory", 21, 21, "illegal operation on a directory",
    Inappropriate;
    "Invalid argument", 22, 22, "invalid argument", Invalid;
    "Too many open files", 24, 24, "too many open files", Exhausted;
    "File too large", 27, 27, "file too large", Permission;
    "No space left on device", 28, 28, "no space left on device", Exhausted;
    "Illegal seek", 29, 29, "invalid seek", Unsupported;
    "Read-only file system", 30, 30, "read-only file system", Permission;
    "Broken pipe", 32, 32, "broken pipe", Vanished;
    "Too many levels of symbolic links", 62, 40,
    "too many symbolic links encountered", Invalid;
    "File name too long", 63, 36, "name too long", Invalid;
    "Directory not empty", 66, 39, "directory not empty", Unsatisfied ]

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
  | Invalid -> Invalid_argument (file, details, code)
  | Interrupt -> Interrupted (name, details, code)
  | No_file -> No_file_or_directory (name, details, code)
  | Permission -> Permission_denied (file, details, code)
  | Exhausted -> Resource_exhausted (file, details, code)
  | Inappropriate -> Inappropriate_type (file, details, code)

let strip_prefix prefix s =
  let n = String.length prefix in
  if String.length s >= n && String.sub s 0 n = prefix
  then Some (String.sub s n (String.length s - n))
  else None

(* [message] is the text of a [Sys_error], which may start with a file name
   and a colon. [file] is the name that Lean attaches to the error, if any. *)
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
    | Some i
      when not
             (List.exists
                (fun (text, _, _, _, _) -> text = message)
                errors) ->
      String.trim (String.sub message (i + 1) (String.length message - i - 1))
    | _ -> message
  in
  match List.find_opt (fun (text, _, _, _, _) -> text = message) errors with
  | Some (_, macos, linux_code, details, kind) ->
    let code = if Lazy.force linux then linux_code else macos in
    make_error kind file code details
  | None -> Other_error (message, untag 0)

let[@inline] protect ?file f : _ io =
  match f () with
  | result -> Ok result
  | exception Sys_error message -> Error (decode_error ?file message)
  | exception End_of_file -> Error Unexpected_eof

(* References *)

let[@inline] lean_st_mk_ref (a : Obj.t) = ref a

let[@inline] lean_st_ref_get (r : Obj.t ref) = !r

let[@inline] lean_st_ref_put (r : Obj.t ref) (a : Obj.t) = r := a

(* There is no ownership to take. *)
let[@inline] lean_st_ref_take (r : Obj.t ref) = !r

let[@inline] lean_st_ref_swap (r : Obj.t ref) (a : Obj.t) =
  let old = !r in
  r := a;
  old

(* Streams: Lean's [IO.FS.Stream], field for field. *)

type stream =
  { flush : unit -> unit io;
    read : nativeint -> unit -> bytes io;
    write : bytes -> unit -> unit io;
    get_line : unit -> string io;
    put_str : string -> unit -> unit io;
    is_tty : unit -> bool
  }

(* A line with its terminator, or what is left at the end of the input. *)
let input_line_raw channel =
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
let read_bytes channel count =
  let buffer = Bytes.create count in
  let rec loop read =
    if read = count
    then read
    else
      match In_channel.input channel buffer read (count - read) with
      | 0 -> read
      | n -> loop (read + n)
  in
  let read = loop 0 in
  if read = count then buffer else Bytes.sub buffer 0 read

let unsupported () : _ io =
  Error (Unsupported_operation ("unsupported operation", untag 0))

let output_stream channel =
  { flush = (fun () -> protect (fun () -> Out_channel.flush channel));
    read = (fun _ () -> unsupported ());
    write =
      (fun bytes () ->
        protect (fun () -> Out_channel.output_bytes channel bytes));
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
   example). There is no reference counting here, so writes are flushed
   immediately instead, and the channels are closed when the handle is
   collected. *)

type handle =
  { path : string;
    input : In_channel.t option;
    output : Out_channel.t option;
    mutable reading : bool
  }

let bad_file_descriptor () : _ io =
  Error (Invalid_argument (None, "bad file descriptor", untag 9))

let close handle =
  Option.iter In_channel.close_noerr handle.input;
  Option.iter Out_channel.close_noerr handle.output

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
      let handle = { path; input; output; reading = true } in
      Gc.finalise close handle;
      handle)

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
        f input)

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

let lean_io_prim_handle_read handle count =
  input_of handle (fun input -> read_bytes input (usize_to_int count))

let lean_io_prim_handle_get_line handle = input_of handle input_line_raw

let lean_io_prim_handle_write handle bytes =
  output_of handle (fun output -> Out_channel.output_bytes output bytes)

let lean_io_prim_handle_put_str handle string =
  output_of handle (fun output -> Out_channel.output_string output string)

let lean_io_prim_handle_flush handle =
  protect (fun () -> Option.iter Out_channel.flush handle.output)

let lean_io_prim_handle_rewind handle =
  protect (fun () ->
      Option.iter (fun output -> Out_channel.seek output 0L) handle.output;
      Option.iter (fun input -> resync_input input 0L) handle.input;
      handle.reading <- true)

(* [ftruncate] at the current position. The stdlib cannot truncate an open
   file, so this rewrites the file with what precedes the position, through
   the handle's path: it is not atomic, and it needs the file to be readable
   and still at that path. *)
let lean_io_prim_handle_truncate handle =
  protect (fun () ->
      Option.iter Out_channel.flush handle.output;
      let pos = position handle in
      let length = Int64.to_int pos in
      let prefix =
        In_channel.with_open_bin handle.path (fun input ->
            read_bytes input length)
      in
      let padding = Bytes.make (length - Bytes.length prefix) '\000' in
      Out_channel.with_open_gen [Open_wronly; Open_trunc; Open_binary] 0
        handle.path (fun output ->
          Out_channel.output_bytes output prefix;
          Out_channel.output_bytes output padding);
      Option.iter (fun input -> resync_input input pos) handle.input)

let lean_io_prim_handle_is_tty handle =
  let tty =
    match handle.input, handle.output with
    | Some input, _ -> In_channel.isatty input
    | None, Some output -> Out_channel.isatty output
    | None, None -> false
  in
  untag (Bool.to_int tty)

(* The stdlib has no file locks: locking always succeeds, which is only
   right while no other process locks the file. *)
let lean_io_prim_handle_lock (_ : handle) (_exclusive : int#) : unit io =
  Ok ()

let lean_io_prim_handle_try_lock (_ : handle) (_exclusive : int#) : bool io =
  Ok true

let lean_io_prim_handle_unlock (_ : handle) : unit io = Ok ()

(* Files and directories *)

let lean_io_remove_file path = protect ~file:path (fun () -> Sys.remove path)

let lean_io_create_dir path =
  protect ~file:path (fun () -> Sys.mkdir path 0o777)

let lean_io_remove_dir path = protect ~file:path (fun () -> Sys.rmdir path)

let lean_io_rename source target =
  protect ~file:(source ^ " and/or " ^ target) (fun () ->
      Sys.rename source target)

(* Not atomic, unlike Lean's: the target could appear between the check and
   the renaming. *)
let lean_io_rename_if_new source target =
  let file = source ^ " and/or " ^ target in
  if Sys.file_exists target
  then
    Error (Already_exists (Some file, "file already exists", untag 17))
  else protect ~file (fun () -> Sys.rename source target)

let lean_io_hard_link (_ : string) (_ : string) : unit io =
  Error
    (Unsupported_operation
       ("hard links are not supported by this runtime", untag 0))

(* [IO.FS.DirEntry]s, as root and file name, in the order of [readdir];
   [lean_runtime.ml] makes the array. *)
let read_dir_entries path =
  protect ~file:path (fun () ->
      Array.to_list (Array.map (fun name -> path, name) (Sys.readdir path)))

let lean_io_current_dir () = protect (fun () -> Sys.getcwd ())

(* The physical path of a directory, with symbolic links resolved: the
   stdlib has no [realpath], but [getcwd] gives one. *)
let physical_directory dir =
  let cwd = Sys.getcwd () in
  Sys.chdir dir;
  Fun.protect
    ~finally:(fun () -> Sys.chdir cwd)
    (fun () -> Sys.getcwd ())

let concat dir name =
  if String.ends_with ~suffix:"/" dir then dir ^ name else dir ^ "/" ^ name

(* Symbolic links are resolved in the directory part only: a link to a file
   is not followed. As in Lean, any failure is reported as no such file. *)
let realpath path =
  match
    if Sys.is_directory path
    then physical_directory path
    else
      concat
        (physical_directory (Filename.dirname path))
        (Filename.basename path)
  with
  | result -> Ok result
  | exception Sys_error _ ->
    Error (No_file_or_directory (path, "", untag 2))

let lean_io_realpath path = realpath path

let lean_io_app_path () =
  match realpath Sys.executable_name with
  | Ok _ as path -> path
  | Error _ -> Error (User_error "failed to locate application")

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

(* Whether a directory is a symbolic link to one, found by comparing its
   physical path with that of its parent. *)
let is_link_to_directory path =
  let name = Filename.basename path in
  name <> "." && name <> ".." && name <> "/"
  &&
  match
    ( physical_directory path,
      physical_directory (Filename.dirname path) )
  with
  | self, parent -> self <> concat parent name
  | exception Sys_error _ -> false

(* The stdlib has no [stat]: times are zero, the link count is one and the
   size of anything but a readable regular file is zero. The type is right,
   except that [lstat] is approximated: a symbolic link to a directory is
   recognised, but one to a file is reported as the file. *)
let metadata ~lstat path =
  protect ~file:path (fun () ->
      let file_type =
        if Sys.is_directory path
        then if lstat && is_link_to_directory path then 2 else 0
        else if Sys.is_regular_file path
        then 1
        else 3
      in
      let size =
        if file_type <> 1
        then 0L
        else
          try In_channel.with_open_bin path In_channel.length
          with Sys_error _ -> 0L
      in
      let zero = { sec = Lean_nat.int_of_int 0; nsec = untag 0 } in
      { accessed = zero;
        modified = zero;
        byte_size = unbox_int64 size;
        num_links = unbox_int64 1L;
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

(* The stdlib has no monotonic wall clock: this is processor time, which is
   monotonic but does not advance while the process waits or sleeps. *)
let lean_io_mono_nanos_now () =
  Lean_nat.nat_of_int (Float.to_int (Sys.time () *. 1e9))

let lean_io_mono_ms_now () =
  Lean_nat.nat_of_int (Float.to_int (Sys.time () *. 1e3))

let lean_io_get_random_bytes count =
  let count = usize_to_int count in
  if count = 0
  then Ok Bytes.empty
  else
    protect ~file:"/dev/urandom" (fun () ->
        In_channel.with_open_bin "/dev/urandom" (fun input ->
            let bytes = read_bytes input count in
            if Bytes.length bytes < count then raise End_of_file;
            bytes))

(* [IO.sleep] and [dbgSleep]. The stdlib cannot sleep, so this waits busily
   until the processor time of [lean_io_mono_ms_now] has advanced by [ms]:
   at least as long as asked, and the clock agrees. *)
let lean_dbg_sleep ms (f : unit -> 'a) =
  let until = Sys.time () +. (Float.of_int (tag ms) /. 1e3) in
  while Sys.time () < until do
    ()
  done;
  f ()

(* [timeit] prints the time on standard error, in processor time. *)
let lean_io_timeit message (f : unit -> 'a io) =
  let start = Sys.time () in
  let result = f () in
  let seconds = Sys.time () -. start in
  Out_channel.flush Out_channel.stdout;
  if seconds < 1.
  then Printf.eprintf "%s %.3gms\n%!" message (seconds *. 1e3)
  else Printf.eprintf "%s %.3gs\n%!" message seconds;
  result

(* There are no heartbeats, which count allocations in Lean. *)
let lean_io_get_num_heartbeats () = Lean_nat.nat_of_int 0

let lean_io_set_heartbeats (_ : Lean_nat.nat) = ()

let lean_io_process_get_current_dir () = lean_io_current_dir ()

let lean_io_process_set_current_dir path =
  protect ~file:path (fun () -> Sys.chdir path)

(* [exit] flushes the channels, as C's [exit] flushes [stdio]. *)
let lean_io_exit code = exit (tag code)

external sys_exit : int -> 'a = "caml_sys_exit"

let lean_io_force_exit code = sys_exit (tag code)

(* Tasks. Each task is run to completion when it is created, so [Task.get]
   never waits, no task is ever cancelled and the priorities and the [sync]
   flags make no difference. *)

type 'a task = { value : 'a }

let lean_task_pure value = { value }

let lean_task_spawn (f : unit -> 'a) (_prio : Lean_nat.nat) = { value = f () }

let lean_task_get t = t.value

let lean_task_get_own t = t.value

let lean_task_map f t (_prio : Lean_nat.nat) (_sync : int#) =
  { value = f t.value }

let lean_task_bind t f (_prio : Lean_nat.nat) (_sync : int#) = f t.value

let lean_io_as_task (act : unit -> 'a) (_prio : Lean_nat.nat) =
  { value = act () }

let lean_io_map_task f t (_prio : Lean_nat.nat) (_sync : int#) =
  { value = f t.value () }

let lean_io_bind_task t f (_prio : Lean_nat.nat) (_sync : int#) =
  f t.value ()

let lean_io_wait t = t.value

let lean_io_wait_any tasks =
  match tasks with
  | t :: _ -> t.value
  | [] -> failwith "Lean runtime: IO.waitAny of no tasks"

let lean_io_cancel (_ : _ task) = ()

(* [IO.TaskState.finished] *)
let lean_io_get_task_state (_ : _ task) = untag 2

let lean_io_check_canceled () = untag 0

(* Module initialisation *)

(* Not a function of Lean's runtime: the compiler calls it on the result of
   each action run when a module is initialised. *)
let lean_run_init (result : Obj.t io) =
  match result with
  | Ok value -> value
  | Error _ -> failwith "Lean runtime: a module initialiser failed"
