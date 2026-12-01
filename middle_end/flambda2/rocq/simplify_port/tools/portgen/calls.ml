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

(* It takes from tools/declgen, among them: index_key, adapted from ocaml_name
   of print.ml; clean, the expression of comment of crs.ml. *)

(* calls BUILD_ROOT SOURCE_ROOT OUT.tsv FILE.cmt ..

   The calls of the files that are named, from their typed trees: one row for
   each argument of each application, in the order of the PARAMETERS of the
   function that is called (the order in which the typed tree has them, whatever
   order the source writes). It says where a label of the source belongs, which
   an interface alone does not say of an optional argument, of a function that
   is a variable, or of a name that is bound twice. This file follows no file of
   the compiler.

   A typed tree is read only if the digest that it holds of its source is that
   of the file of the same name under SOURCE_ROOT. Nothing is written under
   either root.

   The columns, separated by tabs (a line and a column are those of OCaml: the
   first line is 1, the first column is 0):

   1 the source file, from the root; 2-5 where the application begins and ends:
   line, column, line, column; 6 what the function is: [global] (a value of
   another unit), [file] (a value of a module of the file), [local] (a variable
   or a value of the top of the file), [expression]; 7 its name as the typed
   tree resolves it: for [global] the name that decl/INDEX.tsv has in its first
   column (the unit and the modules as the sources name them), for [file] the
   modules of the file and the name, for [local] the name, empty for an
   expression; 8 the function as the source writes it; 9 how many parameters the
   application lists; 10 the place of this parameter among them, from 1; 11 its
   label, or empty; 12 [optional] if the parameter is optional, else empty; 13
   how the call gives the argument: [labelled] ([~l:v]), [pun] ([~l]),
   [optional] ([?l:v]), [optional-pun] ([?l]), [place] (without a label),
   [not-given] (an optional argument that the call does not give: the compiler
   passes [None]), [left-out] (the call does not give it and its result is a
   function of it); 14-17 where the text of the argument begins and ends,
   without its label (empty if the call does not write it); 18-19 where its
   label begins (the [~] or the [?]; empty without one); 20 the place of the
   argument among those that the call writes, in the order of the text, from 1
   (empty if it is not written). *)

open Typedtree

let source_text = ref ""

let rows : string list ref = ref []

let clean s =
  String.concat " "
    (List.filter
       (fun w -> w <> "")
       (String.split_on_char ' '
          (String.map (function '\n' | '\t' | '\r' -> ' ' | c -> c) s)))

let text_of (l : Location.t) =
  let a = l.loc_start.pos_cnum and b = l.loc_end.pos_cnum in
  if a >= 0 && b >= a && b <= String.length !source_text
  then String.sub !source_text a (b - a)
  else ""

let line_col (p : Lexing.position) = p.pos_lnum, p.pos_cnum - p.pos_bol

(* The line and the column of a character of the source. *)
let position_of (offset : int) : int * int =
  let line = ref 1 and bol = ref 0 in
  String.iteri
    (fun i c ->
      if i < offset && c = '\n'
      then (
        incr line;
        bol := i + 1))
    !source_text;
  !line, offset - !bol

let is_ident_char = function
  | 'a' .. 'z' | 'A' .. 'Z' | '0' .. '9' | '_' | '\'' -> true
  | _ -> false

(* How the source gives an argument whose text begins at [start]: the mark ([~]
   or [?]) and where it stands, and whether the label has a value after it
   ([~l:v]) or is the value ([~l]). *)
let written_label (start : int) : (char * int * bool) option =
  let s = !source_text in
  let rec blanks i =
    if i >= 0 && (s.[i] = ' ' || s.[i] = '\n' || s.[i] = '\t')
    then blanks (i - 1)
    else i
  in
  (* a pun: the mark stands just before the text *)
  if start > 0 && (s.[start - 1] = '~' || s.[start - 1] = '?')
  then Some (s.[start - 1], start - 1, false)
  else
    let i = blanks (start - 1) in
    if i >= 0 && s.[i] = ':'
    then
      let rec name j =
        if j >= 0 && is_ident_char s.[j] then name (j - 1) else j
      in
      let j = name (i - 1) in
      if j >= 0 && j < i - 1 && (s.[j] = '~' || s.[j] = '?')
      then Some (s.[j], j, true)
      else None
    else None

(* A name of another unit as decl/INDEX.tsv has it in its first column: the unit
   by the name that the sources write, an operator in brackets, a name of the
   standard library's first module without that module, a name of a module that
   the file makes with a functor without the unit that declares it. *)
let index_key (comps : string list) : string =
  let is_identifier s =
    s <> ""
    && String.for_all is_ident_char s
    && not
         (List.mem s ["mod"; "land"; "lor"; "lxor"; "lsl"; "lsr"; "asr"; "or"])
  in
  let comps =
    match List.rev comps with
    | last :: rest when not (is_identifier last) ->
      List.rev (("( " ^ last ^ " )") :: rest)
    | _ -> comps
  in
  match comps with
  | "Stdlib" :: rest -> String.concat "." rest
  | u :: rest when Common.is_local_unit u -> String.concat "." rest
  | u :: rest -> String.concat "." (Common.short_unit u :: rest)
  | [] -> ""

let function_of env (f : expression) : string * string =
  match f.exp_desc with
  | Texp_ident (p, _, _) -> (
    match Reader.resolve env p with
    | Donor.Global comps -> "global", index_key comps
    | Donor.Predef s -> "global", s
    | Donor.Local (name, _) -> "local", name
    | Donor.In_file (_, name) ->
      let rec modules (p : Path.t) =
        match p with
        | Pident id -> [Ident.name id]
        | Pdot (p, s) -> modules p @ [s]
        | Papply _ | Pextra_ty _ -> []
      in
      ( "file",
        String.concat "."
          (match p with Pdot (m, _) -> modules m @ [name] | _ -> [name]) ))
  | _ -> "expression", ""

let application (file : string) (e : expression) (f : expression)
    (args : (Asttypes.arg_label * apply_arg) list) =
  let env = Reader.env_of e.exp_env in
  let kind, path = function_of env f in
  let n = List.length args in
  (* each argument: its label, whether the parameter is optional, how it is
     given, the place of its text, the place of its label *)
  let described =
    List.map
      (fun ((label : Asttypes.arg_label), (a : apply_arg)) ->
        let name, optional =
          match label with
          | Nolabel -> "", false
          | Labelled s -> s, false
          | Optional s -> s, true
        in
        let of_text (v : expression) =
          if v.exp_loc.loc_ghost
          then "place", None, None
          else
            let start = v.exp_loc.loc_start.pos_cnum in
            match written_label start with
            | Some ('~', at, true) -> "labelled", Some v.exp_loc, Some at
            | Some ('~', at, false) -> "pun", Some v.exp_loc, Some at
            | Some (_, at, true) -> "optional", Some v.exp_loc, Some at
            | Some (_, at, false) -> "optional-pun", Some v.exp_loc, Some at
            | None -> "place", Some v.exp_loc, None
        in
        let given, span, label_at =
          match a with
          | Omitted () -> "left-out", None, None
          | Arg v -> (
            match v.exp_desc with
            | Texp_construct (_, { cstr_name = "None"; _ }, [])
              when optional && v.exp_loc.loc_ghost ->
              "not-given", None, None
            | Texp_construct (_, { cstr_name = "Some"; _ }, [inner])
              when optional && v.exp_loc.loc_ghost ->
              (* [~l:v] for an optional parameter: the compiler makes the
                 [Some] *)
              of_text inner
            | _ -> of_text v)
        in
        name, optional, given, span, label_at)
      args
  in
  (* the order of the text *)
  let starts =
    List.sort compare
      (List.filter_map
         (fun (_, _, _, span, label_at) ->
           match span, label_at with
           | _, Some at -> Some at
           | Some (l : Location.t), None -> Some l.loc_start.pos_cnum
           | None, None -> None)
         described)
  in
  let rank at =
    let rec go i = function
      | [] -> ""
      | x :: rest -> if x = at then string_of_int i else go (i + 1) rest
    in
    go 1 starts
  in
  let l1, c1 = line_col e.exp_loc.loc_start in
  let l2, c2 = line_col e.exp_loc.loc_end in
  List.iteri
    (fun i (name, optional, given, span, label_at) ->
      let span_text =
        match span with
        | Some (l : Location.t) ->
          let a, b = line_col l.loc_start and c, d = line_col l.loc_end in
          Printf.sprintf "%d\t%d\t%d\t%d" a b c d
        | None -> "\t\t\t"
      in
      let label_text =
        match label_at with
        | Some at ->
          let a, b = position_of at in
          Printf.sprintf "%d\t%d" a b
        | None -> "\t"
      in
      let rank =
        match span, label_at with
        | _, Some at -> rank at
        | Some (l : Location.t), None -> rank l.loc_start.pos_cnum
        | None, None -> ""
      in
      rows
        := Printf.sprintf
             "%s\t%d\t%d\t%d\t%d\t%s\t%s\t%s\t%d\t%d\t%s\t%s\t%s\t%s\t%s\t%s"
             file l1 c1 l2 c2 kind path
             (clean (text_of f.exp_loc))
             n (i + 1) name
             (if optional then "optional" else "")
             given span_text label_text rank
           :: !rows)
    described

let read build_root source_root cmt_file =
  Common.build_root := build_root;
  Common.source_root := source_root;
  match Cmt_format.read_cmt cmt_file with
  | exception _ -> prerr_endline (cmt_file ^ ": not read")
  | cmt -> (
    match cmt.cmt_annots, cmt.cmt_sourcefile with
    | Implementation str, Some source ->
      let in_tree = Filename.concat source_root source in
      if
        (not (Sys.file_exists in_tree))
        ||
        match cmt.cmt_source_digest with
        | Some d -> Digest.file in_tree <> d
        | None -> true
      then
        prerr_endline
          (cmt_file ^ ": the typed tree was not made from the file of the tree")
      else (
        Common.init_load_path cmt;
        Envaux.reset_cache ();
        source_text := In_channel.with_open_bin in_tree In_channel.input_all;
        let iterator =
          { Tast_iterator.default_iterator with
            expr =
              (fun sub e ->
                (match e.exp_desc with
                | Texp_apply (f, args) -> application source e f args
                | _ -> ());
                Tast_iterator.default_iterator.expr sub e)
          }
        in
        iterator.structure iterator str)
    | _ -> prerr_endline (cmt_file ^ ": not the typed tree of an implementation")
    )

let () =
  match Array.to_list Sys.argv with
  | _ :: build_root :: source_root :: out :: files ->
    List.iter (read build_root source_root) files;
    let oc = open_out out in
    List.iter (fun r -> output_string oc (r ^ "\n")) (List.sort compare !rows);
    close_out oc
  | _ ->
    prerr_endline "usage: calls BUILD_ROOT SOURCE_ROOT OUT.tsv FILE.cmt ..";
    exit 2
