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

(* scope FILE.cmt : WHAT EACH CONSTRUCTOR AND EACH FIELD OF A FILE MEANS. One
   row for each place of the typed tree FILE.cmt where OCaml gave a declaration
   to the name of a constructor or of a field: a constructor in an expression or
   in a pattern, a field of a record expression or of a record pattern, a field
   that is read or set, and a field that a record update keeps (the file does
   not write its name there). The row has, between tabs: the kind of the place;
   the name as the file writes it; the name; the declaration; its shape; the
   line; the top-level definition around the place.

   THE DEFINITION: the modules of the file around the place and the names that
   its [let] binds ([Later.make]; [a,b] for a [let] of a pair); empty outside a
   definition of a value. One row more, of the kind "definition", for each
   top-level definition: its last line (where a place has its shape), its first
   line, and the definition.

   THE DECLARATION. For a type of another compilation unit: that unit and the
   number of the declaration there, which is the same for every file that reads
   the same compiled interface. For a type of the file itself: the word "file"
   (the shape then says which). For a field of the inline record of a
   constructor: the words "inline record"; it goes with its constructor, which
   has a row of its own.

   THE SHAPE says how a value is laid out. For a constructor: how many constant
   and how many other constructors its type has, its tag (an unboxed constructor
   has the tag "unboxed"), the number of its arguments, and the fields of its
   inline record in order if it has one. For a field: the fields of its record
   in order, whether the record is one of floats or is unboxed, and its
   position. Two declarations of one name and one shape lay a value out in the
   same way: a type that a unit gives again with its definition ([type t = M.t =
   A | B]) is such a second declaration.

   A MADE NAME: one row more, of the kind "made name", for each type that the
   file declares under a name that begins with [port__] (tools/portgen makes
   such a name for the strings of a type): the name, THE WAYS IN WHICH THE FILE
   CAN WRITE THAT DECLARATION, the line, the modules around it. The ways are:
   the identifier that the typed tree has for the type (the name and a number:
   one declaration, one identifier), which is the name written bare; and, for
   each module of the file around the type, the identifier of that module, the
   names of the modules inside it and the name, which is the name written from
   outside that module ([First/12.port__5_First_1_t]). And one row of the kind
   "made name used" for each place where such a name stands as a type: the name,
   the way in which the file writes it there (the identifier at the head of the
   path that OCaml resolved, and the names after it), the line.

   WHAT IT DOES NOT LIST: an expression that names an extension constructor by
   itself ([[%extension_constructor E]]).

   scope -args FILE.cmt : the directory where the compiler ran when it made the
   typed tree; the digest of the source that it read; then the arguments that it
   was given, one a line.

   scope -attributes FILE.ml : the line of each attribute of the file that sets
   warnings ([warning], [ocaml.warning]), by the compiler's own parser; and the
   line of each token of the file that the compiler's lexer does not place at
   that line of that file (a line directive stands before it).

   tools/scope.py reads the rows of a source of the compiler and of its
   extracted file, and says where a name of the extracted file means another
   declaration than in the source. This program reads typed trees with the
   compiler's own library, as tools/portgen does: the OCaml of the PATH must be
   the one that made them. It reads only. This file follows no file of the
   compiler. *)
open Typedtree

let own = ref ""

let declaration (u : Shape.Uid.t) =
  match u with
  | Item { comp_unit; id; _ } ->
    if comp_unit = !own then "file" else Printf.sprintf "%s#%d" comp_unit id
  | Predef s -> "predef:" ^ s
  | Compilation_unit s -> "unit:" ^ s
  | Internal -> "internal"

let tag (t : Data_types.constructor_tag) =
  match t with
  | Cstr_constant i -> Printf.sprintf "constant %d" i
  | Cstr_block i -> Printf.sprintf "block %d" i
  | Cstr_unboxed -> "unboxed"
  | Cstr_extension (p, _) -> "extension " ^ Path.name p

let constructor (cd : Data_types.constructor_description) =
  ( declaration cd.cstr_uid,
    Printf.sprintf
      "a variant of %d constant and %d other constructors: %s, %d arguments%s"
      cd.cstr_consts cd.cstr_nonconsts (tag cd.cstr_tag) cd.cstr_arity
      (match cd.cstr_inlined with
      | None -> ""
      | Some { type_kind = Type_record (fields, _); _ } ->
        Printf.sprintf ", the inline record { %s }"
          (String.concat "; "
             (List.map
                (fun (l : Types.label_declaration) -> Ident.name l.ld_id)
                fields))
      | Some _ -> ", an inline record that is not a record") )

let field (ld : Data_types.label_description) =
  match ld.lbl_repres with
  | Record_inlined _ | Record_extension _ -> "inline record", "-"
  | (Record_regular | Record_float | Record_unboxed _) as r ->
    ( declaration ld.lbl_uid,
      Printf.sprintf "the record { %s }%s: field %d"
        (String.concat "; "
           (Array.to_list
              (Array.map
                 (fun (l : Data_types.label_description) -> l.lbl_name)
                 ld.lbl_all)))
        (match r with
        | Record_float -> " of floats"
        | Record_unboxed _ -> ", unboxed"
        | _ -> "")
        ld.lbl_pos )

(* the modules of the file around a place (their names, and the identifiers that
   the typed tree has for them), and the top-level definition *)
let modules = ref []

let module_identifiers = ref []

let definition = ref ""

let within (id : Ident.t option) f =
  let names = !modules and identifiers = !module_identifiers in
  (match id with
  | Some id ->
    modules := Ident.name id :: names;
    module_identifiers := Ident.unique_name id :: identifiers
  | None ->
    modules := "_" :: names;
    module_identifiers := "_" :: identifiers);
  f ();
  modules := names;
  module_identifiers := identifiers

(* the ways in which the file can write a type that it declares here *)
let ways (id : Ident.t) =
  let rec outside identifiers names inner =
    match identifiers, names with
    | i :: identifiers, n :: names ->
      String.concat "." ((i :: inner) @ [Ident.name id])
      :: outside identifiers names (n :: inner)
    | _ -> []
  in
  String.concat " | "
    (Ident.unique_name id :: outside !module_identifiers !modules [])

(* the way in which the file writes a type at a place *)
let rec way (p : Path.t) =
  match p with
  | Pident id -> Ident.unique_name id
  | Pdot (p, name) -> way p ^ "." ^ name
  | _ -> "not a name: " ^ Path.name p

let structure_item sub (i : structure_item) =
  let default () = Tast_iterator.default_iterator.structure_item sub i in
  match i.str_desc with
  | Tstr_value (_, bindings) when !definition = "" ->
    List.iter
      (fun (vb : value_binding) ->
        let names = List.map Ident.name (pat_bound_idents vb.vb_pat) in
        definition
          := String.concat "." (List.rev !modules @ [String.concat "," names]);
        Printf.printf "definition\t-\t-\t-\t%d\t%d\t%s\n"
          vb.vb_loc.loc_end.pos_lnum vb.vb_loc.loc_start.pos_lnum !definition;
        sub.Tast_iterator.value_binding sub vb;
        definition := "")
      bindings
  | Tstr_module { mb_id; _ } when !definition = "" -> within mb_id default
  | Tstr_recmodule bindings when !definition = "" ->
    List.iter
      (fun (mb : module_binding) ->
        within mb.mb_id (fun () -> sub.Tast_iterator.module_binding sub mb))
      bindings
  | Tstr_type (_, declarations) ->
    List.iter
      (fun (d : type_declaration) ->
        let n = Ident.name d.typ_id in
        if String.length n > 6 && String.sub n 0 6 = "port__"
        then
          Printf.printf "made name\t%s\t%s\t%s\t-\t%d\t%s\n" n n (ways d.typ_id)
            d.typ_loc.loc_start.pos_lnum
            (String.concat "." (List.rev !modules)))
      declarations;
    default ()
  | _ -> default ()

let row kind written name (decl, shape) (loc : Location.t) =
  Printf.printf "%s\t%s\t%s\t%s\t%s\t%d\t%s\n" kind written name decl shape
    loc.loc_start.pos_lnum !definition

let lid (l : Longident.t Location.loc) =
  try String.concat "." (Longident.flatten l.txt) with _ -> "?"

let expr sub (e : expression) =
  (match e.exp_desc with
  | Texp_construct (l, cd, _) ->
    row "constructor" (lid l) cd.cstr_name (constructor cd) e.exp_loc
  | Texp_record { fields; _ } ->
    Array.iter
      (fun ((ld : Data_types.label_description), def) ->
        match def with
        | Overridden (l, _) ->
          row "field of a record expression" (lid l) ld.lbl_name (field ld)
            e.exp_loc
        | Kept _ ->
          row "field kept by a record update" "-" ld.lbl_name (field ld)
            e.exp_loc)
      fields
  | Texp_field (_, l, ld) ->
    row "field read" (lid l) ld.lbl_name (field ld) e.exp_loc
  | Texp_setfield (_, l, ld, _) ->
    row "field set" (lid l) ld.lbl_name (field ld) e.exp_loc
  | _ -> ());
  Tast_iterator.default_iterator.expr sub e

let pat : type k. Tast_iterator.iterator -> k general_pattern -> unit =
 fun sub p ->
  (match p.pat_desc with
  | Tpat_construct (l, cd, _, _) ->
    row "constructor of a pattern" (lid l) cd.cstr_name (constructor cd)
      p.pat_loc
  | Tpat_record (fields, _) ->
    List.iter
      (fun (l, (ld : Data_types.label_description), _) ->
        row "field of a record pattern" (lid l) ld.lbl_name (field ld) p.pat_loc)
      fields
  | _ -> ());
  Tast_iterator.default_iterator.pat sub p

let typ sub (t : core_type) =
  (match t.ctyp_desc with
  | Ttyp_constr (path, _, _)
    when String.length (Path.last path) > 6
         && String.sub (Path.last path) 0 6 = "port__" ->
    Printf.printf "made name used\t%s\t%s\t%s\t-\t%d\t%s\n" (Path.last path)
      (Path.last path) (way path) t.ctyp_loc.loc_start.pos_lnum !definition
  | _ -> ());
  Tast_iterator.default_iterator.typ sub t

let () =
  match Array.to_list Sys.argv with
  | [_; "-args"; file] ->
    let cmt = Cmt_format.read_cmt file in
    print_endline cmt.cmt_builddir;
    print_endline
      (match cmt.cmt_source_digest with
      | Some d -> Digest.to_hex d
      | None -> "-");
    Array.iter print_endline cmt.cmt_args
  | [_; "-attributes"; file] ->
    let channel = open_in_bin file in
    let lexbuf = Lexing.from_channel channel in
    Location.init lexbuf file;
    let attribute sub (a : Parsetree.attribute) =
      (match a.attr_name.txt with
      | "warning" | "ocaml.warning" ->
        Printf.printf "%d\n" a.attr_loc.loc_start.pos_lnum
      | _ -> ());
      Ast_iterator.default_iterator.attribute sub a
    in
    let it = { Ast_iterator.default_iterator with attribute } in
    it.structure it (Parse.implementation lexbuf);
    close_in channel;
    let text = In_channel.with_open_bin file In_channel.input_all in
    let lexbuf = Lexing.from_string text in
    Location.init lexbuf file;
    Lexer.init ();
    let line = ref 1 and read = ref 0 in
    let rec tokens () =
      match Lexer.token lexbuf with
      | EOF -> ()
      | _ ->
        let p = Lexing.lexeme_start_p lexbuf in
        while !read < p.pos_cnum do
          if text.[!read] = '\n' then incr line;
          incr read
        done;
        if p.pos_lnum <> !line || p.pos_fname <> file
        then Printf.printf "%d\n" !line;
        tokens ()
    in
    tokens ()
  | [_; file] -> (
    let cmt = Cmt_format.read_cmt file in
    own := cmt.cmt_modname;
    match cmt.cmt_annots with
    | Implementation s ->
      let it =
        { Tast_iterator.default_iterator with expr; pat; structure_item; typ }
      in
      it.structure it s
    | _ ->
      prerr_endline ("scope: " ^ file ^ " is not the typed tree of a whole file");
      exit 2)
  | _ ->
    prerr_endline "scope [-args] FILE.cmt | scope -attributes FILE.ml";
    exit 2
