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

(* guard_test : the small tests of the guard of comments and strings (rocq.ml,
   THE COMMENTS AND THE STRINGS THAT THE TOOL WRITES). build.sh compiles and
   runs it: a test that does not hold stops the build. This file follows no file
   of the compiler. *)

let refused f = match f () with exception Rocq.Unsafe _ -> true | _ -> false

let hostile = "a *) Definition x := 1. (* b.ml"

let tests : (string * (unit -> bool)) list =
  [ ( "a comment under the rule is written as it is",
      fun () ->
        Rocq.seal (Rocq.checked_comments "(* a \"b\" c *)") = "(* a \"b\" c *)"
    );
    ( "comments one after the other",
      fun () ->
        Rocq.seal (Rocq.checked_comments "(* a *)\n(* b *)")
        = "(* a *)\n(* b *)" );
    ( "a comment that is laid out again is checked again",
      fun () ->
        Rocq.seal
          (Rocq.checked_comments ("  " ^ Rocq.checked_comments "(* a *)"))
        = "  (* a *)" );
    ( "an end of a comment inside a comment",
      fun () ->
        refused (fun () ->
            Rocq.checked_comments "(* a *) Definition x := 1. (* b *)") );
    ( "an opening of a comment inside a comment",
      fun () -> refused (fun () -> Rocq.checked_comments "(* a (* b *) c *)") );
    ( "an opening that the last character of the text would make",
      fun () -> refused (fun () -> Rocq.checked_comments "(* a (*)") );
    ( "an odd number of quotes in a comment",
      fun () -> refused (fun () -> Rocq.checked_comments "(* a \" b *)") );
    ( "a text that is no comment",
      fun () -> refused (fun () -> Rocq.checked_comments "Definition x := 1.")
    );
    ( "a path with other characters",
      fun () -> Rocq.path_ok "a/b-c_d.ml" && not (Rocq.path_ok hostile) );
    ( "such a path in the first comment",
      fun () ->
        refused (fun () ->
            Rocq.checked_comments ("(* This file follows " ^ hostile ^ " *)"))
    );
    ( "a comment that is written past the function",
      fun () ->
        refused (fun () -> Rocq.seal "Definition a := 1.\n(* not checked *)\n")
    );
    ( "an end of a comment outside a comment",
      fun () -> refused (fun () -> Rocq.seal "Definition a := 1. *)\n") );
    ( "a string that is written past the function",
      fun () -> refused (fun () -> Rocq.seal "Extract Constant a => \"b\".\n")
    );
    ( "a string through the function, its quotes doubled",
      fun () ->
        Rocq.seal ("Extract Constant a => " ^ Rocq.quote "b \"c\" (* d" ^ ".")
        = "Extract Constant a => \"b \"\"c\"\" (* d\"." );
    ( "a string inside a comment that is checked",
      fun () ->
        refused (fun () ->
            Rocq.checked_comments ("(* " ^ Rocq.quote "a" ^ " *)")) );
    ( "one of the four characters where no mark may be",
      fun () ->
        refused (fun () -> Rocq.checked_comments "(* a \003 b *)")
        && refused (fun () -> Rocq.checked_block "(*OCAML\na \001 b\nOCAML*)")
        && refused (fun () -> Rocq.quote "a \003 b")
        && refused (fun () -> Rocq.seal "a \002 b")
        && refused (fun () -> Rocq.seal "a \001 b") );
    ( "lines of OCaml with a comment in them",
      fun () ->
        refused (fun () ->
            Rocq.checked_block "(*OCAML\nlet x = 1 (* c *)\nOCAML*)") );
    ( "lines of OCaml with a string",
      fun () ->
        Rocq.seal (Rocq.checked_block "(*OCAML\nlet x = \"s\"\nOCAML*)")
        = "(*OCAML\nlet x = \"s\"\nOCAML*)" );
    ( "lines of OCaml with one quote",
      fun () ->
        refused (fun () -> Rocq.checked_block "(*OCAML\nlet x = '\"'\nOCAML*)")
    );
    ( "a mark has no width",
      fun () -> Rocq.len (Rocq.checked_comments "(* a *)") = 7 ) ]

let () =
  let failed =
    List.filter
      (fun (_, test) -> match test () with b -> not b | exception _ -> true)
      tests
  in
  List.iter
    (fun (name, _) -> prerr_endline ("guard_test: FAILED: " ^ name))
    failed;
  Printf.printf "guard_test: %d tests, %d failed\n" (List.length tests)
    (List.length failed);
  if failed <> [] then exit 1
