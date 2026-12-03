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

(* order BUILD_ROOT SOURCE_ROOT OUT.tsv FILE.cmt ..

   The places of the files that are named where a [match] takes apart a tuple
   that is written in place, [match e1, e2 with ..], with no exception case, and
   two or more of the parts of the tuple are not at rest: from the typed trees.
   The compiler of this tree and OCaml 5.4.1 evaluate the parts of such a tuple
   in the order of the text, and no [let] of the source says that order; so each
   such place is one where the meaning of the source hangs on what the compiler
   does, and tools/portgen/run.sh holds this list against
   tools/portgen/MATCHED-TUPLES.tsv. This file follows no file of the compiler.
   It reads the typed trees only, and no text of the source.

   A typed tree is read only if the digest that it holds of its source is that
   of the file of the same name under SOURCE_ROOT. Nothing is written under
   either root.

   WHAT A PART IS (column 4, one letter a part, in the order of the text).

   V: at rest: a name, a constant, a function, [lazy e], or a constructor, a
   tuple, a record or an array whose parts are at rest.

   F: at rest: a field that cannot be assigned, of a part at rest.

   M: a read of a field that can be assigned.

   P: an application whose type is a function type, of parts at rest: a call
   that leaves arguments out, or a function that answers a function (the typed
   tree does not tell them apart). The second may run something before it
   answers, so P is not at rest.

   C: anything else: it may run a call.

   A row is written for a place with two parts or more among M, P and C.

   The columns, separated by tabs: 1 the source file, from the root; 2 the line;
   3 the column (the first is 0); 4 the letters; 5 the definition of the top of
   the file (or of a module of the file) that holds the place, with its
   modules. *)

open Typedtree

let rows : string list ref = ref []

let is_function_type (e : expression) =
  let ty =
    try Ctype.expand_head (Common.env_of e.exp_env) e.exp_type
    with _ -> e.exp_type
  in
  match Types.get_desc ty with Tarrow _ -> true | _ -> false

let given (args : (Asttypes.arg_label * apply_arg) list) =
  List.filter_map
    (fun (_, a) -> match a with Arg e -> Some e | Omitted () -> None)
    args

let rec letter (e : expression) : char =
  let all_rest l =
    List.for_all
      (fun e -> match letter e with 'V' | 'F' -> true | _ -> false)
      l
  in
  match e.exp_desc with
  | Texp_ident _ | Texp_constant _ | Texp_function _ | Texp_lazy _ -> 'V'
  | Texp_construct (_, _, args) -> if all_rest args then 'V' else 'C'
  | Texp_tuple parts -> if all_rest (List.map snd parts) then 'V' else 'C'
  | Texp_variant (_, None) -> 'V'
  | Texp_variant (_, Some a) -> if all_rest [a] then 'V' else 'C'
  | Texp_array (_, parts) -> if all_rest parts then 'V' else 'C'
  | Texp_record { fields; extended_expression = None; _ } ->
    if
      all_rest
        (List.filter_map
           (fun (_, d) ->
             match d with Overridden (_, e) -> Some e | Kept _ -> None)
           (Array.to_list fields))
    then 'V'
    else 'C'
  | Texp_field (r, _, lbl) -> (
    match letter r, lbl.lbl_mut with
    | ('V' | 'F'), Immutable -> 'F'
    | ('V' | 'F'), Mutable -> 'M'
    | _ -> 'C')
  | Texp_apply (f, args) ->
    if
      is_function_type e
      && List.for_all
           (fun e -> match letter e with 'V' | 'F' | 'P' -> true | _ -> false)
           (f :: given args)
    then 'P'
    else 'C'
  | _ -> 'C'

let definition : string list ref = ref []

let report (e : expression) (parts : expression list) =
  let parts =
    List.stable_sort
      (fun (a : expression) (b : expression) ->
        compare a.exp_loc.loc_start.pos_cnum b.exp_loc.loc_start.pos_cnum)
      parts
  in
  let letters = List.map letter parts in
  if
    List.length (List.filter (fun c -> c = 'M' || c = 'P' || c = 'C') letters)
    >= 2
  then
    let l = e.exp_loc.loc_start in
    rows
      := Printf.sprintf "%s\t%d\t%d\t%s\t%s" l.pos_fname l.pos_lnum
           (l.pos_cnum - l.pos_bol)
           (String.of_seq (List.to_seq letters))
           (String.concat "." (List.rev !definition))
         :: !rows

let rec has_exception : type k. k general_pattern -> bool =
 fun p ->
  match p.pat_desc with
  | Tpat_exception _ -> true
  | Tpat_or (a, b, _) -> has_exception a || has_exception b
  | _ -> false

let expression (e : expression) =
  match e.exp_desc with
  | Texp_match ({ exp_desc = Texp_tuple parts; _ }, cases, effects, _) ->
    let exn =
      List.exists (fun (c : computation case) -> has_exception c.c_lhs) cases
      || effects <> []
    in
    if not exn then report e (List.map snd parts)
  | _ -> ()

let rec name_of : type k. k general_pattern -> string =
 fun p ->
  match p.pat_desc with
  | Tpat_var (id, _, _) -> Ident.name id
  | Tpat_alias (_, id, _, _, _) -> Ident.name id
  | Tpat_value v -> name_of (v :> pattern)
  | _ -> "(a pattern)"

let read build_root source_root cmt_file =
  Common.build_root := build_root;
  Common.source_root := source_root;
  match Cmt_format.read_cmt cmt_file with
  | exception _ ->
    prerr_endline (cmt_file ^ ": not read");
    exit 1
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
      then (
        prerr_endline
          (cmt_file ^ ": the typed tree was not made from the file of the tree");
        exit 1)
      else (
        Common.init_load_path cmt;
        Envaux.reset_cache ();
        definition := [];
        let d = Tast_iterator.default_iterator in
        let depth = ref 0 in
        let iterator =
          { d with
            expr =
              (fun sub e ->
                expression e;
                incr depth;
                d.expr sub e;
                decr depth);
            value_binding =
              (fun sub vb ->
                if !depth = 0
                then (
                  definition := name_of vb.vb_pat :: !definition;
                  d.value_binding sub vb;
                  definition := List.tl !definition)
                else d.value_binding sub vb);
            module_binding =
              (fun sub mb ->
                if !depth = 0
                then (
                  definition
                    := (match mb.mb_id with
                       | Some id -> Ident.name id
                       | None -> "_")
                       :: !definition;
                  d.module_binding sub mb;
                  definition := List.tl !definition)
                else d.module_binding sub mb)
          }
        in
        iterator.structure iterator str)
    | _ ->
      prerr_endline (cmt_file ^ ": not the typed tree of an implementation");
      exit 1)

let () =
  match Array.to_list Sys.argv with
  | _ :: build_root :: source_root :: out :: files ->
    List.iter (read build_root source_root) files;
    let key r =
      match String.split_on_char '\t' r with
      | f :: l :: c :: _ -> f, int_of_string l, int_of_string c
      | _ -> r, 0, 0
    in
    let oc = open_out out in
    List.iter
      (fun r -> output_string oc (r ^ "\n"))
      (List.sort (fun a b -> compare (key a) (key b)) !rows);
    close_out oc
  | _ ->
    prerr_endline "usage: order BUILD_ROOT SOURCE_ROOT OUT.tsv FILE.cmt ..";
    exit 2
