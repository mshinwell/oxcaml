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

   The places of the files that are named where the ORDER in which the parts of
   one construct are evaluated is fixed by no [let] and no sequence of the
   source, and two or more of the parts are not at rest: from the typed trees.
   OCaml's manual leaves that order unsaid. The compiler of this tree and OCaml
   5.4.1 evaluate the last part first in a call (the argument of the last
   PARAMETER of the function first, whatever the order in which arguments with
   labels are written), a tuple that is built, a constructor, a record (the last
   field OF THE TYPE first, whatever the order in which the fields are written),
   an array, a field write and a matched tuple with an exception case; and they
   evaluate in the order of the text the parts of a tuple that is written in
   place as what a [match] takes apart (no exception case), the values of [let
   .. and ..], the two bounds of [for] and the values of binding operators. So a
   place of this list is a place where the meaning of the source hangs on what
   the compiler does. This file follows no file of the compiler. Its way of
   reading a typed tree is that of calls.ml.

   A typed tree is read only if the digest that it holds of its source is that
   of the file of the same name under SOURCE_ROOT. Nothing is written under
   either root.

   THE CONSTRUCTS (column 4), each with its parts, one paragraph each.

   [matched tuple]: [match e1, e2 with ..], the tuple written in place, no
   exception case: the parts of the tuple, evaluated in the order of the text.

   [matched tuple, exception case]: the same with an exception case: the last
   part first.

   [tuple]: any other tuple that is built.

   [call]: the function and the arguments that the call gives. Not [&&] and
   [||], which say their own order.

   [pipe]: [x |> f] and [f @@ x]: the two sides. (The two compilers of this tree
   do not evaluate them in the same order when [f] is itself a call with a
   labelled argument: tests/order/README.md.) The typed tree that is read has a
   pipe as the call [f x]: it is told from a call by the text between the two
   sides, which is the operator (comments apart).

   [constructor]: the arguments of a constructor (a list that is written with
   brackets is constructors, one in the other).

   [record]: the fields that are written, and the record after [with].

   [array]: the elements.

   [field write]: [e1.f <- e2].

   [let and]: the values of [let x = e1 and y = e2], not recursive, evaluated in
   the order of the text.

   [for]: the two bounds, evaluated in the order of the text.

   [binding operators]: the values of [let* x = e1 and* y = e2], evaluated in
   the order of the text.

   WHAT A PART IS (column 5, one letter a part, in the order of the text: the
   parts of a call or of a record are put in that order here, the typed tree has
   them in the order of the declaration).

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
   3 the column (the first is 0); 4 the construct; 5 the letters; 6 how many of
   the parts are M or C; 7 the definition of the top of the file (or of a module
   of the file) that holds the place, with its modules; 8 for a constructor its
   name, for a call or a pipe the function as the source writes it; 9 the first
   100 characters of the text of the place. *)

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

(* THE TOKENS OF THE SOURCE, by the compiler's own lexer (the lexer of the OCaml
   whose typed tree is read): the whole file once, from its first byte; for each
   token that is not a comment the places of its first byte and after its last,
   and whether it is a bracket. This program has no reading of OCaml's text of
   its own: what is a comment, a string, a character or a quoted string is what
   the lexer says. *)
let tokens : (int * int * bool) array ref = ref [||]

let lex_source () =
  let lexbuf = Lexing.from_string !source_text in
  Lexer.print_warnings := false;
  Lexer.init ();
  let rec go acc =
    match Lexer.token_with_comments lexbuf with
    | Parser.EOF -> List.rev acc
    (* a comment is no token here, nor is the end of a line *)
    | Parser.COMMENT _ | Parser.DOCSTRING _ | Parser.EOL -> go acc
    | t ->
      let bracket =
        match t with Parser.LPAREN | Parser.RPAREN -> true | _ -> false
      in
      go
        (( lexbuf.Lexing.lex_start_p.Lexing.pos_cnum,
           lexbuf.Lexing.lex_curr_p.Lexing.pos_cnum,
           bracket )
        :: acc)
  in
  tokens := Array.of_list (go [])

(* The text between two places of the source, without comments, white space and
   brackets: the tokens that stand whole between the two places, but for the
   brackets, with nothing between them. *)
let between a b =
  if a >= 0 && b >= a && b <= String.length !source_text
  then
    String.concat ""
      (List.filter_map
         (fun (first, last, bracket) ->
           if first >= a && last <= b && not bracket
           then Some (String.sub !source_text first (last - first))
           else None)
         (Array.to_list !tokens))
  else ""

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

let report (e : expression) construct name (parts : expression list) =
  let parts =
    List.stable_sort
      (fun (a : expression) (b : expression) ->
        compare a.exp_loc.loc_start.pos_cnum b.exp_loc.loc_start.pos_cnum)
      parts
  in
  let letters = List.map letter parts in
  let count p = List.length (List.filter p letters) in
  if count (fun c -> c = 'M' || c = 'P' || c = 'C') >= 2
  then
    let l = e.exp_loc.loc_start in
    let text = clean (text_of e.exp_loc) in
    let text =
      if String.length text > 100 then String.sub text 0 100 else text
    in
    rows
      := Printf.sprintf "%s\t%d\t%d\t%s\t%s\t%d\t%s\t%s\t%s" l.pos_fname
           l.pos_lnum (l.pos_cnum - l.pos_bol) construct
           (String.of_seq (List.to_seq letters))
           (count (fun c -> c = 'M' || c = 'C'))
           (String.concat "." (List.rev !definition))
           name text
         :: !rows

let rec has_exception : type k. k general_pattern -> bool =
 fun p ->
  match p.pat_desc with
  | Tpat_exception _ -> true
  | Tpat_or (a, b, _) -> has_exception a || has_exception b
  | _ -> false

(* The tuples that a [match] takes apart in place: they are reported with the
   match, not as tuples that are built. *)
let matched : expression list ref = ref []

let expression (e : expression) =
  match e.exp_desc with
  | Texp_match
      (({ exp_desc = Texp_tuple parts; _ } as scrutinee), cases, effects, _) ->
    matched := scrutinee :: !matched;
    let exn =
      List.exists (fun (c : computation case) -> has_exception c.c_lhs) cases
      || effects <> []
    in
    report e
      (if exn then "matched tuple, exception case" else "matched tuple")
      "" (List.map snd parts)
  | Texp_tuple parts ->
    if not (List.memq e !matched) then report e "tuple" "" (List.map snd parts)
  | Texp_apply (f, args) -> (
    let name = clean (text_of f.exp_loc) in
    match f.exp_desc with
    | Texp_ident (p, _, _) when List.mem (Path.name p) ["Stdlib.&&"; "Stdlib.||"]
      ->
      ()
    | _ -> (
      let fl = f.exp_loc in
      match given args with
      | [a] when between a.exp_loc.loc_end.pos_cnum fl.loc_start.pos_cnum = "|>"
        ->
        report e "pipe" name [a; f]
      | [a] when between fl.loc_end.pos_cnum a.exp_loc.loc_start.pos_cnum = "@@"
        ->
        report e "pipe" name [f; a]
      | parts -> report e "call" name (f :: parts)))
  | Texp_construct (_, c, args) -> report e "constructor" c.cstr_name args
  | Texp_record { fields; extended_expression; _ } ->
    report e "record" ""
      (List.filter_map
         (fun (_, d) ->
           match d with Overridden (_, e) -> Some e | Kept _ -> None)
         (Array.to_list fields)
      @ Option.to_list extended_expression)
  | Texp_array (_, parts) -> report e "array" "" parts
  | Texp_setfield (r, _, _, v) -> report e "field write" "" [r; v]
  | Texp_let (Nonrecursive, vbs, _) when List.length vbs >= 2 ->
    report e "let and" "" (List.map (fun vb -> vb.vb_expr) vbs)
  | Texp_for (_, _, a, b, _, _) -> report e "for" "" [a; b]
  | Texp_letop { let_; ands; _ } when ands <> [] ->
    report e "binding operators" ""
      (List.map (fun (b : binding_op) -> b.bop_exp) (let_ :: ands))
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
        source_text := In_channel.with_open_bin in_tree In_channel.input_all;
        (match lex_source () with
        | () -> ()
        | exception _ ->
          prerr_endline
            (cmt_file
           ^ ": the compiler's lexer does not read the file of the tree");
          exit 1);
        matched := [];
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
