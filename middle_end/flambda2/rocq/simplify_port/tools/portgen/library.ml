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

(* library DECL_DIR SOURCE_ROOT OUT.tsv

   Makes tools/portgen/LIBRARY.tsv: for each function of the standard library
   that decl/INDEX.tsv has and that is a value of a unit of the library itself,
   the number of arguments below which a partial application of it runs nothing,
   read from the tree's own stdlib/ by THE COMPILER'S OWN PARSER. tools/portgen
   looks the number up there ([Tables.runs_nothing_by_the_library]); it does not
   read the library. tools/portgen/run.sh runs this program and holds what it
   writes against the table of the folder.

   This program is no part of the tool. It is linked with the parser of the
   tree, as the build of the compiler has it compiled (the library ocamlcommon
   of BUILD_ROOT), because the standard library of the tree is written in the
   language of the tree's compiler, which the parser of the OCaml that builds
   the tool does not read. This file follows no file of the compiler.

   THE ROWS OF THE INDEX THAT ARE READ: kind [value], the name [Unit.f] with [f]
   a plain name, and the place [stdlib/unit.mli] (the value is declared after
   the interface of that unit). A value of a module inside a unit, of the result
   of a functor, an operator: no row, and the tool then says nothing.

   THE COUNT, on the parse tree of stdlib/unit.ml (the rule of tools/papp.py,
   THE STANDARD LIBRARY): - the definitions are the bindings [let f ..] and [and
   f ..] among the items of the unit itself; - a binding counts the parameters
   that are written before its [=], if every one is a plain name, [_] or [()],
   without a label, and nothing constrains the result; otherwise it says
   nothing; - one more for the cases of a [function] that is its body; - those
   of a [fun] that is its body, if every parameter before is a name: up to the
   first that is not plain, and no further if its result is constrained; - the
   number of the row is the least count, if every binding says something. A
   function with no binding there (an [external], a value that the unit takes
   from another), or with a binding that says nothing, or whose number is 0, has
   no row.

   A ROW: the name [Unit.f], the number, the file [stdlib/unit.ml], and the name
   that Git gives the bytes of that file ([Blob]): the tool refuses a table that
   is not of the file that is there. *)
open Parsetree

let kind_of_pattern (p : pattern) =
  match p.ppat_desc with
  | Ppat_var _ | Ppat_any -> `Name
  | Ppat_construct ({ txt = Longident.Lident "()"; _ }, None) -> `Unit
  | _ -> `Other

let kind_of_param (p : function_param) =
  match p.pparam_desc with
  | Pparam_val (Nolabel, None, pat) -> kind_of_pattern pat
  | Pparam_val _ | Pparam_newtype _ -> `Other

let constrained (c : function_constraint) =
  c.ret_type_constraint <> None
  || c.ret_mode_annotations <> []
  || c.mode_annotations <> []

let rec plain_prefix k = function
  | (`Name | `Unit) :: rest -> plain_prefix (k + 1) rest
  | _ -> k

(* [n] parameters are counted; [e] is a body *)
let rec through_fun n (e : expression) : int =
  match e.pexp_desc with
  | Pexp_function (params, c, body) -> (
    let kinds = List.map kind_of_param params in
    let k = plain_prefix 0 kinds in
    if k < List.length kinds || constrained c
    then n + k
    else
      match body with
      | Pfunction_cases _ -> n + k + 1
      | Pfunction_body e' ->
        if List.for_all (fun x -> x = `Name) kinds
        then through_fun (n + k) e'
        else n + k)
  | _ -> n

let count_binding (vb : value_binding) : int option =
  if vb.pvb_constraint <> None || vb.pvb_modes <> []
  then None
  else
    let e = vb.pvb_expr in
    match e.pexp_desc with
    | Pexp_function (params, c, body) when e.pexp_loc.loc_ghost -> (
      (* [let f p1 .. pk = body] *)
      let kinds = List.map kind_of_param params in
      let k = List.length kinds in
      if plain_prefix 0 kinds < k || constrained c
      then None
      else
        match body with
        | Pfunction_cases _ -> Some (k + 1)
        | Pfunction_body e' ->
          if List.for_all (fun x -> x = `Name) kinds
          then Some (through_fun k e')
          else Some k)
    | _ -> Some (through_fun 0 e)

let name_of (vb : value_binding) =
  match vb.pvb_pat.ppat_desc with
  | Ppat_var n -> Some n.txt
  | Ppat_constraint ({ ppat_desc = Ppat_var n; _ }, _, _) -> Some n.txt
  | _ -> None

let read_file path =
  let ic = open_in_bin path in
  let n = in_channel_length ic in
  let s = really_input_string ic n in
  close_in ic;
  s

(* A unit of the library: the name that Git gives its text, and its items. *)
let units : (string, (string * structure) option) Hashtbl.t = Hashtbl.create 31

let unit_of root file =
  match Hashtbl.find_opt units file with
  | Some u -> u
  | None ->
    let u =
      match
        let text = read_file (Filename.concat root file) in
        let lexbuf = Lexing.from_string text in
        Location.init lexbuf file;
        Blob.of_text text, Parse.implementation lexbuf
      with
      | u -> Some u
      | exception _ -> None
    in
    Hashtbl.replace units file u;
    u

let is_name w =
  w <> ""
  && ((w.[0] >= 'a' && w.[0] <= 'z') || w.[0] = '_')
  && String.for_all
       (fun c ->
         (c >= 'a' && c <= 'z')
         || (c >= 'A' && c <= 'Z')
         || (c >= '0' && c <= '9')
         || c = '_' || c = '\'')
       w

let head =
  [ "# THE FUNCTIONS OF THE STANDARD LIBRARY OF WHICH A PARTIAL APPLICATION RUNS";
    "# NOTHING: the name in OCaml, the number of arguments below which it runs";
    "# nothing, the file of the tree that defines it, and the name that Git \
     gives";
    "# the bytes of that file. tools/portgen/library.ml writes this table from";
    "# decl/INDEX.tsv and the tree's stdlib/, read by the compiler's own \
     parser,";
    "# and says what the number is; tools/portgen/run.sh makes it again and \
     stops";
    "# if it is not this one. tools/portgen reads it (tables.ml) and does not \
     read";
    "# the library. Not edited by hand." ]

let () =
  match Sys.argv with
  | [| _; decl; root; out |] ->
    let rows = ref [] in
    List.iter
      (fun l ->
        match String.split_on_char '\t' l with
        | [ocaml; _; "value"; _; place] -> (
          match String.split_on_char '.' ocaml with
          | [unit_; name]
            when unit_ <> ""
                 && unit_.[0] >= 'A'
                 && unit_.[0] <= 'Z'
                 && is_name name
                 && not (List.mem_assoc ocaml !rows) -> (
            let file = "stdlib/" ^ String.uncapitalize_ascii unit_ ^ ".ml" in
            if place = file ^ "i"
            then
              match unit_of root file with
              | None -> ()
              | Some (blob, items) ->
                let counts =
                  List.concat_map
                    (fun (i : structure_item) ->
                      match i.pstr_desc with
                      | Pstr_value (_, bindings) ->
                        List.filter_map
                          (fun vb ->
                            if name_of vb = Some name
                            then Some (count_binding vb)
                            else None)
                          bindings
                      | _ -> [])
                    items
                in
                if counts <> [] && not (List.mem None counts)
                then
                  let n =
                    List.fold_left
                      (fun m c -> match c with Some n -> min m n | None -> m)
                      max_int counts
                  in
                  if n > 0
                  then
                    rows
                      := ( ocaml,
                           Printf.sprintf "%s\t%d\t%s\t%s" ocaml n file blob )
                         :: !rows)
          | _ -> ())
        | _ -> ())
      (String.split_on_char '\n' (read_file (Filename.concat decl "INDEX.tsv")));
    let oc = open_out_bin out in
    List.iter
      (fun l -> output_string oc (l ^ "\n"))
      (head @ List.sort compare (List.map snd !rows));
    close_out oc
  | _ ->
    prerr_endline "usage: library DECL_DIR SOURCE_ROOT OUT.tsv";
    exit 2
