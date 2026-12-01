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

(* It takes from tools/declgen, among them: ocaml_name, adapted from
   print.ml. *)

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
  | u :: rest when Common.is_local_unit u ->
    (* a module that a file makes with a functor: INDEX.tsv has its things by
       the name that the file gives the module *)
    String.concat "." rest
  | u :: rest -> String.concat "." (Common.short_unit u :: rest)
  | [] -> ""

let find kind comps =
  let of_unit (r : row) =
    match comps with
    | u :: _ when Common.is_local_unit u ->
      let prefix = u ^ "." in
      let n = String.length prefix in
      String.length r.rocq > n && String.sub r.rocq 0 n = prefix
    | _ -> true
  in
  List.filter
    (fun r -> r.kind = kind && of_unit r)
    (Hashtbl.find_all by_ocaml (ocaml_name comps))

let find_rocq rocq = Hashtbl.find_opt by_rocq rocq

(* The eliminator that decl/ declares for a record type that it keeps abstract
   ([match_T]: the record, and a function of its fields in the order of the
   type). *)
let eliminator comps : row option =
  List.find_opt
    (fun r -> r.kind = "eliminator")
    (Hashtbl.find_all by_ocaml ("match on " ^ ocaml_name comps))

(* The function that decl/ declares for the coercion to [int] of a private type
   ([(x :> int)]). *)
let coercion_to_int comps : row option =
  List.find_opt
    (fun r -> r.kind = "coercion")
    (Hashtbl.find_all by_ocaml ("(x :> int) of " ^ ocaml_name comps))

(* Does a declared function, given [given] arguments only, run nothing? The rule
   of tools/lint.py: yes when its realisation is a function of more parameters,
   or its realisation is its name and its definition has more. *)
let runs_nothing_by_the_table rocq ~given =
  match Hashtbl.find_opt arities rocq with
  | None -> false
  | Some a -> (
    given < a.realisation
    ||
    match a.definition with
    | Some d -> a.realisation = 0 && given < d
    | None -> false)

(* A function of the standard library: ARITIES.tsv has no number for it. The
   rule of tools/papp.py (THE STANDARD LIBRARY, and its count of parameters):
   the name is [Unit.f], INDEX.tsv says that it is declared after
   stdlib/unit.mli, and each line [let f ..] or [and f ..] at the margin of
   stdlib/unit.ml of the tree has more parameters than [given]: the plain names,
   [_] and [()] before its [=], one more for the cases of a [function] at the
   head of its body, and those of a [fun] there if every parameter before is a
   plain name. Any other reading says nothing. (The comments of the file are not
   made blank, as that tool does: a comment among the parameters says nothing
   here.) *)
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

let words s =
  List.filter
    (fun w -> w <> "")
    (String.split_on_char ' '
       (String.map (function '\n' | '\t' | '\r' -> ' ' | c -> c) s))

(* The parameters of [p1 .. pk = BODY] that are taken before anything runs. *)
let count_parameters (rest : string) : int option =
  match String.index_opt rest '=' with
  | None -> None
  | Some i ->
    let group = words (String.sub rest 0 i) in
    if not (List.for_all (fun w -> is_name w || w = "()") group)
    then None
    else
      let starts_with_word word s =
        let n = String.length word in
        String.length s >= n
        && String.sub s 0 n = word
        && (String.length s = n
           ||
           match s.[n] with
           | 'a' .. 'z' | 'A' .. 'Z' | '0' .. '9' | '_' | '\'' -> false
           | _ -> true)
      in
      let rec more n (group : string list) (body : string) =
        let body = String.trim body in
        if starts_with_word "function" body
        then n + 1
        else if not (starts_with_word "fun" body && List.for_all is_name group)
        then n
        else
          (* [fun q1 .. ->]: the text up to the first [-], which must begin the
             arrow *)
          match String.index_opt body '-' with
          | Some j when j + 1 < String.length body && body.[j + 1] = '>' -> (
            let group = words (String.sub body 3 (j - 3)) in
            let rec plain n = function
              | [] -> Some n
              | w :: rest ->
                if is_name w || w = "()" then plain (n + 1) rest else None
            in
            match plain n group with
            | None ->
              (* the parameters before the one that is not plain are counted *)
              let rec upto n = function
                | w :: rest when is_name w || w = "()" -> upto (n + 1) rest
                | _ -> n
              in
              upto n group
            | Some n' ->
              more n' group
                (String.sub body (j + 2) (String.length body - j - 2)))
          | _ -> n
      in
      Some
        (more (List.length group) group
           (String.sub rest (i + 1) (String.length rest - i - 1)))

let runs_nothing_by_the_library rocq ~given =
  match Hashtbl.find_opt by_rocq rocq with
  | None -> false
  | Some r -> (
    match String.split_on_char '.' r.ocaml with
    | [unit; name]
      when unit <> "" && unit.[0] >= 'A' && unit.[0] <= 'Z' && is_name name -> (
      let source = String.uncapitalize_ascii unit ^ ".ml" in
      if r.place <> "stdlib/" ^ source ^ "i"
      then false
      else
        let path =
          Filename.concat (Filename.concat !Common.source_root "stdlib") source
        in
        match
          let ic = open_in_bin path in
          let n = in_channel_length ic in
          let s = really_input_string ic n in
          close_in ic;
          Array.of_list (String.split_on_char '\n' s)
        with
        | exception _ -> false
        | ls ->
          let definition =
            Str.regexp
              ("^\\(let\\|and\\)\\([ \t]*\\[@[^]]*\\]\\)*\\([ \t]+rec\\)?\\([ \
                \t]*\\[@[^]]*\\]\\)*[ \t]+" ^ Str.quote name
             ^ "\\([^A-Za-z0-9_'].*\\)?$")
          in
          let found = ref [] in
          Array.iteri
            (fun k l ->
              if Str.string_match definition l 0
              then
                let rest = try Str.matched_group 5 l with Not_found -> "" in
                let following =
                  List.init
                    (min 7 (Array.length ls - k - 1))
                    (fun i -> ls.(k + 1 + i))
                in
                found
                  := count_parameters (String.concat " " (rest :: following))
                     :: !found)
            ls;
          !found <> []
          && List.for_all
               (fun c -> match c with Some n -> n > given | None -> false)
               !found)
    | _ -> false)

let partial_application_runs_nothing rocq ~given =
  runs_nothing_by_the_table rocq ~given
  || runs_nothing_by_the_library rocq ~given

(* The name in Rocq of a module of the sources (the unit, then the modules):
   that of a row of INDEX.tsv for a thing of that module. [None]: decl/ declares
   nothing of such a module. *)
let module_names : (string, string option) Hashtbl.t = Hashtbl.create 97

let module_rocq (comps : string list) : string option =
  let ocaml = ocaml_name (comps @ ["x"]) in
  let prefix = String.sub ocaml 0 (String.length ocaml - 1) in
  match Hashtbl.find_opt module_names prefix with
  | Some r -> r
  (* the standard library itself: its things have no module before their name in
     the table, and any row would begin with the empty prefix *)
  | None when prefix = "" -> None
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

(* The types that decl/ has: INDEX.tsv names those that are abstract or
   abbreviations; a variant or a record that decl/ mirrors is an Inductive or a
   Record of a file of decl/, and its name is read there: the sentences that
   begin [Inductive NAME], [with NAME], [Record NAME], [Parameter NAME : Type]
   and [Definition NAME .. : Type :=], under the modules that are open where
   they stand. *)
let types : (string, int) Hashtbl.t = Hashtbl.create 997

(* The parameters that the binders [(A B : Type) (C : Type)] at the start of a
   text name. *)
let binders_arity (text : string) : int =
  let n = String.length text in
  let rec skip i = if i < n && text.[i] = ' ' then skip (i + 1) else i in
  let rec go i count =
    let i = skip i in
    if i < n && text.[i] = '('
    then
      match String.index_from_opt text i ')' with
      | None -> count
      | Some j ->
        let inside = String.sub text (i + 1) (j - i - 1) in
        let names =
          match String.index_opt inside ':' with
          | Some k -> String.sub inside 0 k
          | None -> inside
        in
        go (j + 1)
          (count
          + List.length
              (List.filter (fun w -> w <> "") (String.split_on_char ' ' names))
          )
    else count
  in
  go 0 0

(* The arrows of [: Type -> Type -> Type]. *)
let arrows_arity (text : string) : int =
  let rec count i acc =
    match String.index_from_opt text i '>' with
    | Some j when j > 0 && text.[j - 1] = '-' -> count (j + 1) (acc + 1)
    | Some j -> count (j + 1) acc
    | None -> acc
  in
  count 0 0

let word_after prefix line =
  let n = String.length prefix in
  if String.length line > n && String.sub line 0 n = prefix
  then
    let rec stop i =
      if
        i < String.length line
        &&
        match line.[i] with
        | 'a' .. 'z' | 'A' .. 'Z' | '0' .. '9' | '_' | '\'' -> true
        | _ -> false
      then stop (i + 1)
      else i
    in
    let j = stop n in
    if j > n
    then
      Some
        (String.sub line n (j - n), String.sub line j (String.length line - j))
    else None
  else None

let contains ~sub s =
  let n = String.length sub and m = String.length s in
  let rec go i = i + n <= m && (String.sub s i n = sub || go (i + 1)) in
  go 0

let load_types decl_dir =
  Array.iter
    (fun file ->
      if Filename.check_suffix file ".v"
      then
        let unit = Filename.chop_suffix file ".v" in
        let modules = ref [] in
        let add name arity =
          Hashtbl.replace types
            (String.concat "." ((unit :: List.rev !modules) @ [name]))
            arity
        in
        List.iter
          (fun line ->
            let line = String.trim line in
            match word_after "Module Type " line with
            | Some (name, _) -> modules := name :: !modules
            | None -> (
              match word_after "Module " line with
              | Some (name, rest) ->
                let rest = String.trim rest in
                if String.length rest >= 2 && String.sub rest 0 2 = ":="
                then ()
                else if contains ~sub:("End " ^ name ^ ".") rest
                then ()
                else modules := name :: !modules
              | None -> (
                match word_after "End " line with
                | Some (_, _) -> (
                  match !modules with _ :: rest -> modules := rest | [] -> ())
                | None -> (
                  let first prefixes =
                    List.find_map (fun p -> word_after p line) prefixes
                  in
                  match
                    first ["Inductive "; "with "; "Record "; "Variant "]
                  with
                  | Some (name, rest) -> add name (binders_arity rest)
                  | None -> (
                    match word_after "Parameter " line with
                    | Some (name, rest)
                      when let rest = String.trim rest in
                           String.length rest >= 6
                           && String.sub rest 0 6 = ": Type" ->
                      add name (arrows_arity rest)
                    | _ -> (
                      match word_after "Definition " line with
                      | Some (name, rest) when contains ~sub:": Type :=" rest ->
                        add name (binders_arity rest)
                      | _ -> ()))))))
          (lines (Filename.concat decl_dir file)))
    (Sys.readdir decl_dir)

(* The name in Rocq of a type of the sources (the unit, the modules, the name):
   the name itself, where a word that Rocq reserves or a name that a value has
   too takes [_] (decl/README.md, Names). *)
let find_type (comps : string list) : string option =
  match find "type" comps with
  | row :: _ -> Some row.rocq
  | [] ->
    let comps =
      match comps with
      | "Stdlib" :: rest -> "Stdlib_" :: rest
      | u :: rest when Common.is_local_unit u -> u :: rest
      | u :: rest -> Common.short_unit u :: rest
      | [] -> []
    in
    let rec candidates = function
      | [] -> [[]]
      | c :: rest ->
        let rest = candidates rest in
        List.map (fun r -> c :: r) rest
        @ List.map (fun r -> (c ^ "_") :: r) rest
    in
    List.find_map
      (fun c ->
        let name = String.concat "." c in
        if Hashtbl.mem types name then Some name else None)
      (candidates comps)

(* The constructor of that name of the type that is declared at [place]. *)
let constructor_at ~name ~place : row option =
  Hashtbl.fold
    (fun (ocaml : string) (r : row) acc ->
      match acc with
      | Some _ -> acc
      | None ->
        if
          r.kind = "constructor" && r.place = place
          &&
          match List.rev (String.split_on_char '.' ocaml) with
          | last :: _ -> last = name
          | [] -> false
        then Some r
        else None)
    by_ocaml None

(* The parameters that the type has in Rocq, if a file of decl/ was read for
   it. *)
let type_arity (rocq : string) : int option = Hashtbl.find_opt types rocq

(* The name that decl/ gives to an instance of a type by a polymorphic variant
   ([[ `Unarized ] Flambda_arity.t] is [Flambda_arity.t_Unarized]). *)
let find_type_instance ~(tags : string list) (comps : string list) : row option
    =
  let key =
    Printf.sprintf "[ %s ] %s"
      (String.concat " | " (List.map (fun t -> "`" ^ t) tags))
      (ocaml_name comps)
  in
  List.find_opt (fun r -> r.kind = "type") (Hashtbl.find_all by_ocaml key)

(* VARIANTS.tsv: for each variant that decl/ mirrors, its name in OCaml and its
   constructors. *)
let variants : (string, string list) Hashtbl.t = Hashtbl.create 197

let last_component name =
  match List.rev (String.split_on_char '.' name) with
  | last :: _ -> last
  | [] -> name

let load_variants decl_dir =
  List.iter
    (fun l ->
      match String.split_on_char '\t' l with
      | ty :: _ :: constructors :: _ ->
        Hashtbl.replace variants ty
          (List.map last_component
             (List.filter
                (fun c -> c <> "")
                (String.split_on_char ' ' constructors)))
      | _ -> ())
    (lines (Filename.concat decl_dir "VARIANTS.tsv"))

(* Has the type (by its name in Rocq) a constructor of this name? *)
let type_has_constructor (rocq : string) (constructor : string) : bool =
  let strip name =
    String.concat "."
      (List.map
         (fun c ->
           let n = String.length c in
           if n > 1 && c.[n - 1] = '_' then String.sub c 0 (n - 1) else c)
         (String.split_on_char '.' name))
  in
  Hashtbl.fold
    (fun ty constructors found ->
      found || (strip ty = strip rocq && List.mem constructor constructors))
    variants false

(* The tuples with labels that decl/ has as types of one constructor
   (decl/README.md): the labels of the parts, the row of the type and the row of
   its constructor. The name by which INDEX.tsv has such a type is the tuple
   type as OCaml writes it. *)
let labels_of_tuple (text : string) : string option list =
  let n = String.length text in
  let inner =
    if n >= 2 && text.[0] = '(' && text.[n - 1] = ')'
    then String.sub text 1 (n - 2)
    else text
  in
  (* the parts: between [ * ] outside brackets *)
  let parts = ref [] and depth = ref 0 and start = ref 0 in
  String.iteri
    (fun i c ->
      match c with
      | '(' | '[' -> incr depth
      | ')' | ']' -> decr depth
      | '*'
        when !depth = 0 && i > 0
             && inner.[i - 1] = ' '
             && i + 1 < String.length inner
             && inner.[i + 1] = ' ' ->
        parts := String.sub inner !start (i - 1 - !start) :: !parts;
        start := i + 2
      | _ -> ())
    inner;
  parts := String.sub inner !start (String.length inner - !start) :: !parts;
  List.rev_map
    (fun part ->
      match String.index_opt part ':' with
      | Some i when i > 0 && is_identifier (String.sub part 0 i) ->
        Some (String.sub part 0 i)
      | _ -> None)
    !parts

let labelled_tuple (labels : string option list) : (row * row) option =
  let rows kind =
    Hashtbl.fold
      (fun (ocaml : string) (r : row) acc ->
        if
          r.kind = kind
          && r.place = "a tuple with labels"
          && labels_of_tuple ocaml = labels
        then r :: acc
        else acc)
      by_ocaml []
  in
  match rows "type", rows "constructor" with
  | [t], [c] -> Some (t, c)
  | _ -> None
