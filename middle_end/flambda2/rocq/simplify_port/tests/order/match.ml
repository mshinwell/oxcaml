(******************************************************************************
 *                                  OxCaml                                    *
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

(* The order in which the parts of a tuple are evaluated when the tuple is
   written in place as the value that a [match] looks at, and in the forms
   beside it. With no exception case and no effect case the parts of that tuple
   are evaluated from the first to the last. A tuple that is built has its parts
   evaluated from the last to the first: so has a tuple that is a part of the
   matched one, and the matched tuple itself when the match has an exception
   case or an effect case (no effect is performed here: that the case is written
   is enough). Each part prints its name when it is evaluated. It follows no
   file of the compiler. *)
type _ Effect.t += E : unit Effect.t

let say name v =
  print_string name;
  print_char ' ';
  v

let () =
  print_string "match first, second with: evaluated ";
  (match say "first" 1, say "second" 2 with 1, _ -> () | _, _ -> ());
  print_newline ();
  print_string "match first, second, third with: evaluated ";
  (match say "first" 1, say "second" 2, say "third" 3 with
  | 1, 2, _ -> ()
  | _, _, _ -> ());
  print_newline ();
  print_string "match (first, second : int * int) with: evaluated ";
  (match (say "first" 1, say "second" 2 : int * int) with
  | 1, _ -> ()
  | _, _ -> ());
  print_newline ();
  print_string "match first, second with, a guard: evaluated ";
  (match say "first" 1, say "second" 2 with
  | x, y when x > y -> ()
  | _, _ -> ());
  print_newline ();
  print_string "match first, second with, a case names the tuple: evaluated ";
  (match say "first" 1, say "second" 2 with
  | (1, _) as p -> ignore p
  | _, _ -> ());
  print_newline ();
  print_string "match (first, second), third with: evaluated ";
  (match (say "first" 1, say "second" 2), say "third" 3 with
  | (1, _), _ -> ()
  | _, _ -> ());
  print_newline ();
  print_string "match first, second with, an exception case: evaluated ";
  (match say "first" 1, say "second" 2 with
  | 1, _ -> ()
  | _, _ -> ()
  | exception Not_found -> ());
  print_newline ();
  print_string "match first, second with, an effect case: evaluated ";
  (match say "first" 1, say "second" 2 with
  | 1, _ -> ()
  | _, _ -> ()
  | effect E, k -> Effect.Deep.continue k ());
  print_newline ();
  print_string "let x, y = first, second: evaluated ";
  (let x, y = say "first" 1, say "second" 2 in
   ignore (x + y));
  print_newline ();
  print_string "let t = first, second in match t with: evaluated ";
  (let t = say "first" 1, say "second" 2 in
   match t with 1, _ -> () | _, _ -> ());
  print_newline ();
  print_string "match Some (first, second) with: evaluated ";
  (match Some (say "first" 1, say "second" 2) with
  | Some (1, _) -> ()
  | Some _ | None -> ());
  print_newline ();
  print_string "(function ..) (first, second): evaluated ";
  (function 1, _ -> () | _, _ -> ()) (say "first" 1, say "second" 2);
  print_newline ()
