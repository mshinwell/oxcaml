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

(* comments_test : what tools/portgen/comments_test.sh needs of the compiler's
   library. This file follows no file of the compiler.

   comments_test args FILE.cmt : the source that the typed tree names, then the
   words of the command that made it, one a line.

   comments_test words IN.ml OUT.ml : IN with the words of every comment made
   [x]: each byte of a comment after its opening (two characters; three for a
   documentation comment) and before its end that is not white space becomes
   [x].

   comments_test out IN.ml OUT.ml : IN with every comment taken out: each byte
   of a comment, its two marks too, that is not white space becomes a space.

   For both, the comments are those of the compiler's lexer; the file keeps its
   length and its lines. The comments before the first token of the file (the
   notice at its head, which a ported file carries as it is) are left. It prints
   how many comments it has changed. *)

let () =
  match Array.to_list Sys.argv with
  | [_; "args"; file] ->
    let cmt = Cmt_format.read_cmt file in
    print_endline (match cmt.cmt_sourcefile with Some s -> s | None -> "");
    Array.iter print_endline cmt.cmt_args
  | [_; (("words" | "out") as mode); inp; out] ->
    let text = In_channel.with_open_bin inp In_channel.input_all in
    let b = Bytes.of_string text in
    let lexbuf = Lexing.from_string text in
    Lexer.print_warnings := false;
    Lexer.init ();
    let blank (l : Location.t) keep =
      let a = l.loc_start.pos_cnum and z = l.loc_end.pos_cnum in
      if
        not
          (a >= 0
          && z <= String.length text
          && z - a >= 4
          && String.sub text a 2 = "(*"
          && String.sub text (z - 2) 2 = "*)")
      then failwith "a comment that does not stand between its two marks";
      let first, last, fill =
        if mode = "words" then a + keep, z - 3, 'x' else a, z - 1, ' '
      in
      for i = first to last do
        match Bytes.get b i with
        | ' ' | '\n' | '\t' | '\r' -> ()
        | _ -> Bytes.set b i fill
      done
    in
    let rec go seen n =
      match Lexer.token_with_comments lexbuf with
      | Parser.EOF -> n
      | Parser.EOL -> go seen n
      | Parser.COMMENT (_, l) ->
        if seen
        then (
          blank l 2;
          go seen (n + 1))
        else go seen n
      | Parser.DOCSTRING d ->
        if seen
        then (
          blank (Docstrings.docstring_loc d) 3;
          go seen (n + 1))
        else go seen n
      | _ -> go true n
    in
    let n = go false 0 in
    Out_channel.with_open_bin out (fun oc -> Out_channel.output_bytes oc b);
    Printf.printf "%d comments\n" n
  | _ ->
    prerr_endline
      "usage: comments_test args FILE.cmt | comments_test words|out IN.ml \
       OUT.ml";
    exit 2
