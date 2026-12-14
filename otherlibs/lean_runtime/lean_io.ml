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

let other_error message : _ io = Error (Other_error (message, untag 0))

let[@inline] protect f : _ io =
  match f () with
  | result -> Ok result
  | exception Sys_error message -> other_error message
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

let read_bytes channel count =
  let buffer = Bytes.create count in
  let read = In_channel.input channel buffer 0 count in
  Bytes.sub buffer 0 read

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

let input_stream channel =
  { flush = (fun () -> Ok ());
    read =
      (fun count () ->
        protect (fun () -> read_bytes channel (Nativeint.to_int count)));
    write = (fun _ () -> unsupported ());
    get_line = (fun () -> protect (fun () -> input_line_raw channel));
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

(* Module initialisation *)

(* Not a function of Lean's runtime: the compiler calls it on the result of
   each action run when a module is initialised. *)
let lean_run_init (result : Obj.t io) =
  match result with
  | Ok value -> value
  | Error _ -> failwith "Lean runtime: a module initialiser failed"
