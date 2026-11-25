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

(* portgen : writes the Rocq file that follows one file of the compiler, from
   the compiler's typed tree of that file, by the rules of GUIDE.md.

   portgen FILE.cmt BUILD_ROOT SOURCE_ROOT DECL_DIR COMMIT OUT.v
   OUT_ABBREVIATIONS.v KEPT.tsv [-no-bare-constructors] [-not-bare C] ..

   FILE.cmt: the typed tree, under BUILD_ROOT (the _build/default of a build of
   the compiler); SOURCE_ROOT: the root of the sources of the same commit;
   DECL_DIR: the folder decl/ of the port; COMMIT: the commit that the file says
   it follows. It writes OUT.v, and OUT_ABBREVIATIONS.v if the compiler's file
   makes abbreviations of modules (GUIDE.md, section 1). KEPT.tsv says what
   became of each definition and names each construct that was marked, left or
   refused. The exit status is 0 if OUT.v was written, 2 if the file was refused
   (no OUT.v then: KEPT.tsv says why), 1 if the typed tree could not be read.
   [-not-bare C]: a type one of whose constructors is C is not put on the file's
   list of the types whose constructors are printed without their module
   (GUIDE.md, section 7: where OCaml cannot find the type of a bare constructor
   from the place, the type is taken off the list). This file follows no file of
   the compiler. *)

let write path text =
  let oc = open_out_bin path in
  output_string oc text;
  close_out oc

let tab = String.concat "\t"

let one_line s = String.concat " " (String.split_on_char '\n' s)

let () =
  let args = List.tl (Array.to_list Sys.argv) in
  let bare_constructors = not (List.mem "-no-bare-constructors" args) in
  let args = List.filter (fun a -> a <> "-no-bare-constructors") args in
  (* [-not-bare C]: a type that has the constructor C is not listed *)
  let rec split_not_bare = function
    | "-not-bare" :: c :: rest ->
      let args, not_bare = split_not_bare rest in
      args, c :: not_bare
    | a :: rest ->
      let args, not_bare = split_not_bare rest in
      a :: args, not_bare
    | [] -> [], []
  in
  let args, not_bare = split_not_bare args in
  match args with
  | [ cmt;
      build_root;
      source_root;
      decl_dir;
      commit;
      out;
      out_abbreviations;
      kept ] -> (
    Tables.load decl_dir;
    Tables.load_types decl_dir;
    Tables.load_variants decl_dir;
    match Reader.read ~build_root ~source_root cmt with
    | Error why ->
      write kept (tab ["error"; why] ^ "\n");
      prerr_endline ("portgen: " ^ cmt ^ ": " ^ why);
      exit 1
    | Ok file -> (
      let result =
        try
          Ok
            (Port.translate ~decl_dir ~commit ~bare_constructors ~not_bare file)
        with
        | Port.Refused why -> Error why
        | Port.Unported (what, l) ->
          Error
            (Printf.sprintf "line %d: outside any definition: %s" l.line what)
      in
      let rows =
        [tab ["file"; file.source]]
        @ (match result with
          | Ok _ -> []
          | Error why -> [tab ["refused"; one_line why]])
        @ List.rev_map
            (fun (name, line, outcome, words) ->
              tab
                ["definition"; name; string_of_int line; outcome; one_line words])
            !Port.definitions
        @ List.rev_map
            (fun (what, line, outcome) ->
              tab ["kept"; string_of_int line; outcome; one_line what])
            !Port.kept
      in
      write kept (String.concat "\n" rows ^ "\n");
      match result with
      | Ok w ->
        write out w.text;
        Option.iter (write out_abbreviations) w.abbreviations
      | Error why ->
        prerr_endline ("portgen: " ^ file.source ^ ": refused: " ^ why);
        exit 2))
  | _ ->
    prerr_endline
      "usage: portgen FILE.cmt BUILD_ROOT SOURCE_ROOT DECL_DIR COMMIT OUT.v \
       OUT_ABBREVIATIONS.v KEPT.tsv [-no-bare-constructors]";
    exit 1
