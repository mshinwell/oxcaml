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

(* The tables of decl/ that the tool reads: INDEX.tsv (the name in Rocq of each
   declared thing) and ARITIES.tsv (how many parameters the definition of each
   declared function has). decl/README.md says what their columns are. This file
   follows no file of the compiler. *)

type row =
  { ocaml : string;
    rocq : string;
    kind : string;
    arguments : int;
    place : string
  }

let by_ocaml : (string, row) Hashtbl.t = Hashtbl.create 9973

let by_rocq : (string, row) Hashtbl.t = Hashtbl.create 9973

type arity =
  { realisation : int;  (** the parameters of the function that realises it *)
    definition : int option  (** those of its definition, if it was read *)
  }

let arities : (string, arity) Hashtbl.t = Hashtbl.create 9973

let lines path =
  let ic = open_in_bin path in
  let n = in_channel_length ic in
  let s = really_input_string ic n in
  close_in ic;
  List.filter (fun l -> l <> "") (String.split_on_char '\n' s)

let load decl_dir =
  List.iter
    (fun l ->
      match String.split_on_char '\t' l with
      | [ocaml; rocq; kind; arguments; place] ->
        let r =
          { ocaml;
            rocq;
            kind;
            arguments = (try int_of_string arguments with _ -> 0);
            place
          }
        in
        Hashtbl.add by_ocaml ocaml r;
        Hashtbl.add by_rocq rocq r
      | _ -> failwith ("INDEX.tsv: a row of another width: " ^ l))
    (lines (Filename.concat decl_dir "INDEX.tsv"));
  List.iter
    (fun l ->
      match String.split_on_char '\t' l with
      | [_; rocq; realisation; definition; _] ->
        Hashtbl.replace arities rocq
          { realisation = (try int_of_string realisation with _ -> 0);
            definition = (try Some (int_of_string definition) with _ -> None)
          }
      | _ -> failwith ("ARITIES.tsv: a row of another width: " ^ l))
    (lines (Filename.concat decl_dir "ARITIES.tsv"))

(* The name by which INDEX.tsv has a thing: the unit as the sources name it, the
   modules, the name; an operator between parentheses. *)
let is_identifier s =
  s <> ""
  && String.for_all
       (fun c ->
         (c >= 'a' && c <= 'z')
         || (c >= 'A' && c <= 'Z')
         || (c >= '0' && c <= '9')
         || c = '_' || c = '\'')
       s

let ocaml_name comps =
  let comps =
    match List.rev comps with
    | last :: rest
      when (not (is_identifier last))
           || List.mem last
                ["mod"; "land"; "lor"; "lxor"; "lsl"; "lsr"; "asr"; "or"] ->
      List.rev (("( " ^ last ^ " )") :: rest)
    | _ -> comps
  in
  match comps with
  | "Stdlib" :: rest -> String.concat "." rest
  | u :: rest -> String.concat "." (Common.short_unit u :: rest)
  | [] -> ""

let find kind comps =
  List.filter
    (fun r -> r.kind = kind)
    (Hashtbl.find_all by_ocaml (ocaml_name comps))

let find_rocq rocq = Hashtbl.find_opt by_rocq rocq

(* Does a declared function, given [given] arguments only, run nothing? The rule
   of tools/lint.py: yes when its realisation is a function of more parameters,
   or its realisation is its name and its definition has more. *)
let partial_application_runs_nothing rocq ~given =
  match Hashtbl.find_opt arities rocq with
  | None -> false
  | Some a -> (
    given < a.realisation
    ||
    match a.definition with
    | Some d -> a.realisation = 0 && given < d
    | None -> false)

(* The name in Rocq of a module of the sources (the unit, then the modules):
   that of a row of INDEX.tsv for a thing of that module. [None]: decl/ declares
   nothing of such a module. *)
let module_names : (string, string option) Hashtbl.t = Hashtbl.create 97

let module_rocq (comps : string list) : string option =
  let ocaml = ocaml_name (comps @ ["x"]) in
  let prefix = String.sub ocaml 0 (String.length ocaml - 1) in
  match Hashtbl.find_opt module_names prefix with
  | Some r -> r
  | None ->
    let n = List.length comps in
    let k = String.length prefix in
    let found =
      Hashtbl.fold
        (fun (name : string) (r : row) acc ->
          match acc with
          | Some _ -> acc
          | None ->
            if String.length name > k && String.sub name 0 k = prefix
            then
              let rocq = String.split_on_char '.' r.rocq in
              if List.length rocq > n
              then
                Some (String.concat "." (List.filteri (fun i _ -> i < n) rocq))
              else None
            else None)
        by_ocaml None
    in
    Hashtbl.replace module_names prefix found;
    found
